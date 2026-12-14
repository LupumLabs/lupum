# Vav: notes and evidence

This is repository documentation for the `vav` crate. It holds the material
that the crate README carried before the 0.2.0 release: the contract of each
fragment, the parser stack measurements, the Agda and Rzk contacts, the Lean
correspondence, and the commands that rerun the tests, replays and proofs.
Paths to other packages, tools and proofs name files in this repository, and
the `cargo -p` and script commands run from its root. The proof guide is
[`proofs/Vav/mod.adoc`](../proofs/Vav/mod.adoc).

The language is explored in Lean and implemented in Rust with Charon/Aeneas
correspondence proofs. Its initial
aim is to connect rzk, Cubical Agda, and Rust. Vav will depend on Cubical's
geometric types and operations; Issy supplies the Rust contract attribute
for Vav to interpret. The current Boolean
implementation now includes source-bound Rzk emission and restricted quotation.
Finite owned sequences have a concrete syntax with named owners; a general
dCBPV+ elaborator and a general Rzk frontend remain future work. The proof
guide in `proofs/Vav/mod.adoc` describes the current Lean correspondence.

## Shared source admission

`vav::admission` supplies `Signature`, declaration-ordered `Parameter` views,
`Binder`, primitive path recognition and `Depth` to Vav and Belle. Shared
signature admission requires a safe, synchronous, monomorphic function with
the default Rust ABI, no `where` clause, and at most eight plain named inputs
with distinct binders. Binder identity removes
`r#` and applies Unicode NFC. Each consumer still owns its parameter types,
return type, mutability and body policy; `Program::parse` retains its explicit
`::core::primitive::bool` requirement. Issy's compiler-derived scalar observation
language also admits Boolean negation and U32 comparisons. See “Bounded scalar
operators” in `proofs/Issy/README.md`.

Belle bounds UTF-8 identifier spellings to 64 bytes, including a raw prefix,
before allocating normalized binders. Postcondition references allow 66 bytes
so `r#` can prefix a longest admitted non-raw declaration. Vav's `Depth` has
32 levels including the root. Belle's closure postcondition reader preserves
its existing acceptance through recursive depth 32, or 33 levels including its
zero-depth root. These are separate consumer contracts.

## Evaluate an admitted Boolean term

`Program::lower().apply(inputs)` evaluates a borrowed Boolean slice in declaration
order. It reuses the extracted conditional evaluator and allocates nothing during
application. The input length must equal the retained arity, including unused
parameters; `boolean::ArityError` reports both lengths. A closed term takes `&[]`.

The repository's Python bindings in [`py/`](py/README.md) expose this
evaluator as `vav.Program` on standard GIL builds of CPython 3.10 and newer.
They are built from the repository and are not part of the Rust crate.

```rust
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let source = vav::boolean::Program::parse(
        "fn choose(a: ::core::primitive::bool, b: ::core::primitive::bool)
            -> ::core::primitive::bool { a && b }"
            .parse()?,
    )?;
    let lowered = source.lower();
    assert_eq!(lowered.apply(&[true, false]), Ok(false));
    Ok(())
}
```

The generated-code laws in `Vav.Evaluation` prove exact arity refusal and connect
successful application to the admitted source's Boolean meaning. Evaluating one
input does not establish a universally quantified assertion. Parsing and native
Rust compilation retain their existing verification boundaries.

## Source-bound Rzk contact

`Program::rzk()` emits a self-contained Rzk module and independently checks
its conditional syntax, resolved slots, source evaluation table, agreement
witness, and endpoint wrapper. `Program::check_rzk(candidate)` checks that same
complete correspondence for saved text. Its immutable `rzk::Module` borrows
the source `Program`; it cannot outlive or replace that source.

`Module::quote()` returns a fresh pure `Program` with the same scope and lowered
conditional tree. This is quotation of an already source-bound restricted
module, not parsing arbitrary Rzk, recovering original Rust spelling, or
transferring a proof into another checker. Equal truth tables do not authorize
a different conditional tree.

The Rzk pilot accepts up to eight declared inputs, four referenced inputs (16 cases),
and four lowered conditionals. Costly normalization in Rzk 0.11.3 motivated
the referenced-input and conditional budgets. These do not change Rust admission
or Agda emission, and do not promise a bound on external checker runtime. Both generated output and supplied
candidates are limited to 256 KiB. Validation follows retained syntax and the
bounded input scope, never candidate-controlled recursion. Errors expose a
kind and byte offset without echoing candidate text.

The reference table evaluates the admitted source expression independently of
conditional lowering. Case analysis splits only slots occurring in that source;
unused declared inputs remain binders. The module supplies pointwise agreement
between lowering and reference, then restricts that agreement along
`endpoint(t) = (t = 0) or (t = 1)`. No arbitrary interval extension is supplied.
These are proof obligations until the external Rzk checker accepts them.

The replay in `issy/tests/rzk/README.md` checks emitted modules
with Rzk 0.11.3 and tests refusals. The `issy` command line adds exact source-byte identity
and bounded file I/O. Neither Vav API runs a prover or certifies Rust execution;
there is no general adequacy theorem for this new emitter and no Lean/Agda proof
transfer. The owned write/stop/receipt boundary remains separate.

## Current Boolean contact

Add `quote` to use the token construction in this example and the later
assignment and sequence examples.

```rust
use vav::boolean::Program;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let program = Program::parse(quote::quote! {
        fn meet(x: ::core::primitive::bool, y: ::core::primitive::bool)
            -> ::core::primitive::bool { x && y }
    })?;
    let term = program.lower();
    assert_eq!(term.arity(), 2);
    assert_eq!(term.agda()?.as_str(), "(branch (param fzero) (param (fsuc fzero)) (lit false))");
    Ok(())
}
```

`Program::parse` bounds tokens before recursive parsing, admits one function,
normalizes binders using Rust's raw-identifier and NFC rules, and resolves every
parameter against that function's arity. `Program::lower` returns an owned
`Term` with the same scope. Neither type permits callers to replace syntax or
arity independently. `Term::agda` renders and independently checks the term's
constructors, returning `Result<Encoding<'_>, EncodingError>`. An `Encoding`
owns immutable text and borrows the exact lowered `Term`; its `term()` and
`as_str()` accessors cannot substitute either side of that relation.
This intentionally replaces the earlier unchecked `String` return type.

`Term::check_agda(arity, candidate)` checks a saved candidate against that same
retained term. It requires exact arity, constructors, literal values, parameter
indices, and child order. Equal truth tables are insufficient. It accepts only
parenthesized indexed constructor syntax with ASCII space, tab, CR, and LF;
application arguments require separating whitespace. Comments, alternate Agda
expressions, and trailing syntax are refused. `EncodingError` reports a typed
kind and byte offset without echoing candidate text.

Candidates are bounded to 256 KiB before scanning. Recursive checking follows
the admitted tree, never a candidate-controlled tree. Each parameter check
follows its already resolved index. The checker builds no second syntax tree.
The printer's maximum contribution per node is 62 bytes at arity eight; even
the coarse 1,024-source-token bound and three-times lowering bound fit below
256 KiB with ample space for Cubical's fixed wrapper.

The admitted functions are safe, synchronous, monomorphic, optionally `const`,
and use the default Rust ABI. They take zero through eight immutable
`::core::primitive::bool` values with that explicit return type. Expressions
contain Boolean literals, parameters,
`!`, `&&`, `||`, expression blocks, parentheses, and total `if` expressions.
Only documentation attributes are admitted. Calls, mutation, references,
statements, and unclassified syntax are refused with spanned diagnostics.

`boolean::Program::parse` runs no syn. `fragment::Function::parse` checks at
most 1,024 tokens, 32 group levels and 1,024 bytes per literal, then parses
the function into a typed tree whose node kinds are exactly the fragment's;
its rustdoc states the grammar. Every recursive production nests through
`admission::Depth`, so native recursion is a fixed number of frames per level
over at most 32 levels for any token stream; runs of `!`, chains of `&&` and
`||`, and `else if` clauses are loops. A refusal is a `fragment::Refusal`, a
span and a closed `Kind`. `Program::admit` then applies the policy above to
the tree. The tests run both on a 320 KiB thread, about twice the 160 KiB that
the deepest frame chain needed at opt-level 0 on aarch64-apple-darwin, and check
that both agree with the replaced syn path on sampled streams, except for the
narrowings their test lists: inner attributes, attribute values other than one
literal, `fn f<>`, and invisible groups other than around the item, a
visibility, an attribute's contents or value, a block, or an operand.

The recursion bound is read from the code and checked by tests. A recursive
production descends only through `Depth::nested`, which refuses past 32
levels, and one level passes through at most seven parser functions; the item
header is read with loops. The depth tests nest each recursive production to
the last admitted level and refuse one level more at the token that opens it.
Frame bytes are measured, not derived, as above.

The depth bound is also proved of a Lean model, tied to the Rust by reading and
witness tests, not by extraction: `proofs/tools/vav-fragment` models the
expression core of this grammar and proves, for every token stream, that its
parser terminates, enters at most seven parser functions per level (224 frames
at `MAX_DEPTH`), returns trees at most four nodes high per level, accepts exactly
the derivable streams with their unique tree, and refuses for depth, at the
token that opens the level, exactly the streams with a derivation prefix that
needs a level past the limit. The model does not cover the item header, which
the Rust reads with loops, or frame bytes, which stay measured: 160 KiB on the
320 KiB test thread, at opt-level 0 on aarch64-apple-darwin.

`syntax::BoundedTokens` checks at most 1,024 tokens, 32 group levels, 64
operator/branch tokens, and 1,024 bytes per literal before exposing two
consuming parse operations, a closure and a signature, the grammars of Issy's
`post`. Operator tokens are punctuation other than `:`, `,` and `#`,
except that a `:` within a `use` declaration counts; every Rust keyword
(strict, reserved or weak, in any edition) except the path segments and
literals `_`, `self`, `Self`, `crate`, `super`, `true` and `false`; and each
parenthesis or bracket group directly after another group, as in a call or
index chain. An invisible group continues its enclosing `use` declaration or
chain. Boolean expression depth is separately bounded to 32. These limits do
not bound tokenization; file frontends must bound bytes before that step. Belle's `frontend::contract` module supplies contract-name
validation for Issy's `#[issy::settle]`; the `issy` command line supplies
bounded source-file input and explicit Agda replay.

Two guarantees apply. Admission, `BoundedTokens::new` and
`BoundedFunction::new`, does not recurse and runs on any stack. Parsing, every
entry that runs syn (`BoundedTokens::parse_closure`,
`BoundedTokens::parse_signature`, `BoundedFunction::parse` and
`surface::Sequence::parse`), recurses on its caller's stack, which must provide
`syntax::PARSER_STACK_BYTES` (5 MiB); with less, an admitted stream can exhaust
it, and stack exhaustion aborts the process instead of returning an error. The
figure is a caller obligation, measured and not derived: about 1.8 times the
largest need of the largest admitted streams the tests list, with syn 2.0.104
unoptimised and proc-macro2 span locations on, on aarch64-apple-darwin.
Another parser version, target, optimisation level or feature set, or an
unlisted class can need more. rustc 1.98 ran procedural macro expansion with
at least 7.5 MiB in our measurement on that target. The `issy` command line
runs no Vav syn entry: through Belle's `Declaration::parse` it reaches
`fragment::bound`, `Function::parse` and `Program::admit`, while Belle reads
the flat contract arguments with syn under the same bound, all on its main
thread.

Vav has no filesystem or prover capability. The Agda support modules remain
under `vav/agda/Vav`: `Boolean` supplies values, `Target` defines indexed
conditional terms and their interpreter, `Function` supplies total currying
and uncurrying, `Encoding` states mathematical encoding correspondence, and
`Scope` constructs the canonical indexed term from explicit scope evidence.
`boolean::AGDA_MODULES` exposes these five packaged support sources through
immutable `AgdaModule` values. Consumers can bind exact module names and bytes
to an artifact without reopening a mutable checkout. This supplies source
identity, not evidence that Agda checked those sources.
Agda contracts, generated Agda function wrappers, and checker orchestration
belong to consumers.

`Function n` is exactly `n` curried Boolean arguments with a Boolean result;
at arity zero it is a Boolean value. The two conversion round trips preserve
the declaration-ordered `Env n`. `Encoding.function-corresponds` lifts the
existing value correspondence to a Cubical path between curried functions.
It constructs the required input agreement for every finite environment;
encoded terms cannot observe the arbitrary extension outside that environment.
`Boolean.paths-equal` proves that all paths between the same Boolean values
are equal. `Function.paths-equal` extends that result pointwise to every arity,
including zero. Cubical uses this sethood result to prove path-independent
transport of a supplied contract witness without requiring contract fibres
to be propositions. It does not identify distinct witnesses in a fibre.
These are Agda value theorems. They do not identify the corresponding Lean
value or prove the general Rust emitter.

`Scope.Scoped arity numbered` checks every numbered parameter against that
arity. `ofScoped` requires this evidence, so an arbitrary `Numbered` value
cannot claim an indexed representation. The conversion is independent of
the supplied scope witness. `ofScoped-encodes` and `encodes-scoped` establish
both directions between inhabitable scope evidence and an encoding.
`encodes-canonical` and `encodes-unique` identify the exact target of each
encoding. `erase-ofScoped` and `ofScoped-erase` recover the original syntax
in each direction. These laws preserve constructors and numeric parameter
positions, including nullary literals; they do not identify different syntax
trees merely because they evaluate equally.

This is the Agda counterpart of the existing extracted-target boundary:

| Lean (`Vav.Indexed`) | Agda (`Vav.Scope`) |
| --- | --- |
| `ofScoped`, `ofScoped_encodes` | `ofScoped`, `ofScoped-encodes` |
| `Encodes.inScope` | `encodes-scoped` |
| `Encodes.canonical` | `encodes-canonical` |
| `Encodes.unique` | `encodes-unique` |

The Lean functions consume extracted Rust targets and `Usize.val` positions;
the Agda functions consume Agda's `Numbered` values and natural positions.
The matching laws make the representation obligations explicit. They do not
provide a cross-kernel conversion or bind target elaboration to Lean bytes.

## Bounded finite values

`finite::Code` owns a checked tree of `Fin(n)`, ordered sums and ordered
products. `Value` is ordinary supplied data: `Index`, `Left`, `Right` or
`Pair`. `Code::normalize(&value)` borrows that data and returns a private
`Normal` index. `Code::decode(&normal)` constructs a value using the target
code's shape. A normal form can move between any codes of equal width;
decoding checks the width before the index. There is no enumeration of the
code's inhabitants.

```rust
use vav::finite::{Budget, Code, Value};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let ordinal = Code::fin(6, Budget::MAX)?;
    let product = Code::product(
        Code::fin(2, Budget::MAX)?,
        Code::fin(3, Budget::MAX)?,
        Budget::MAX,
    )?;
    let normal = ordinal.index(3)?;
    let value = product.decode(&normal)?;
    assert_eq!(value, Value::Pair(Box::new(Value::Index(1)), Box::new(Value::Index(0))));
    assert_eq!(product.normalize(&value)?, normal);
    Ok(())
}
```

Sums place the left injection before the right. Products use rank `i * b + j`,
where `b` is the right width: in `Fin(2) * Fin(3)`, `(0, 1)` has rank 1 and
`(1, 0)` has rank 3. Zero-width codes are valid but have no accepted index.
Every subcode's width must fit `usize`, including both children beneath a
zero-width product.

`Budget::MAX` allows 193 complete syntax nodes and depth 32, counting the root
as one. `Budget::new(nodes, depth)` accepts lower caps, including zero, and
refuses caps above those maxima. Each constructor checks its complete result;
the budget is not stored in its operands. All branches count even when a
product is empty. Joins check arithmetic overflow before node limits, then
depth limits, and allocate only after those checks. `sum` and `product` consume
both codes; a `JoinRefusal` exposes `error()` and returns the reason plus both
unchanged operands through `into_parts()`.

`Error` distinguishes shape, index, width mismatch, arithmetic overflow and the
two resource limits. Normalization follows the admitted code rather than an
arbitrarily deep supplied tree; decoded values are bounded by that code's
nodes and depth. Allocation retains the allocator's nonreturn boundary.
Construction and destruction of arbitrary caller-created `Value` trees remain
the caller's responsibility. These values do not supply an effectful source
family, receipt, owner or runtime authority.

## Supported assignment declaration

```rust
use vav::{assignment::{Declaration, Lengths}, boolean::{Program, Quotation}};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let term = Program::parse(quote::quote! {
        fn length(witness: ::core::primitive::bool, enabled: ::core::primitive::bool)
            -> ::core::primitive::bool { witness && enabled }
    })?.lower();
    let bytes = term.agda()?.as_str().as_bytes().to_vec();
    let quotation = Quotation::new(term, bytes)?;
    let assignment = Declaration::new(
        quotation.checked_bytes(),
        Lengths { when_false: 0, when_true: 2 },
    )?;
    assert_eq!(assignment.parameters(), 1);
    assert_eq!(assignment.lengths().when_true, 2);
    Ok(())
}
```

`assignment::Declaration` reserves condition slot zero for a supported witness.
Up to seven immutable parameters follow in declaration order. Construction
requires `boolean::CheckedBytes`, an opaque shared view of the exact checked
term and bytes. `Term::check_bytes` validates a borrowed candidate with the
same checker and errors as `check_agda`; `Encoding::checked_bytes` borrows
already checked text. Neither view copies bytes or permits replacing its subject.
The declaration cannot outlive either borrow.

`Quotation` owns a fresh numbered `Program`, its retained `Term`, and supplied
target bytes. Its constructor checks the bytes before allocating the source;
accepted whitespace is retained. `source().lower()` returns the same target.
The source uses literals, parameters, and total conditionals; it does not
recover original Rust operators or parse Rust text. Checked views borrow the
owner without copying or revalidation. The existing borrowed encoding APIs
remain available when an owned source is unnecessary.

`Lengths` stores two `usize` indices, including zero and `usize::MAX`.
These embed into the semantic natural numbers. Admission does not evaluate
the condition, allocate vectors, or supply runtime support or authority.
`Error::WitnessArity` refuses a condition without a witness slot or with more
than eight inputs. The existing Boolean grammar and encoding rules are unchanged.

The actual term wrapper, byte-view checker, assignment constructor, and accessors
are extracted together. `AssignmentAdmission` proves retained identity,
totality, exact scope refusal, and erasure back to the original validator.
`AssignmentRealization.Realizes` requires source scope and the actual successful
calls to construct the existing indexed `SupportedAssignment.Checked` value.
Its natural readout interpretation covers every supported future witness;
the complete filled record and substitution laws apply to that same value.
`UniformAssignment` packages this interpretation as a family compatible with
world and behavior-inclusion restriction. Its readout is the checked condition's
evaluation, and actual extracted substitution preserves the entire family through
the returned owner's realized view. This does not classify arbitrary individual
assignments or supply a general source checker.
`ObservationDescriptor` adds finite Boolean observation binders and a separate
pure length body in Lean. Its substitution laws preserve bound labels and
immutable captures; `ObservationAssignment` connects the checked Boolean
instance to the same source and actual-return proofs. General descriptor
lowering and dependent continuation formation remain separate.

`Vav.Quotation` proves the actual constructor's exact acceptance, refusal,
erasure, and totality. It ties the fresh source to the retained target and
connects assignment admission from that owner's view to `Realizes`. The
late-witness and zero-length fixtures now use this construction. Caller byte
allocation and physical source allocation remain outside the extracted model.
`Declaration::substitute(parameters, replacements)` now constructs an owned
`assignment::Quotation`. Replacement terms use the declared immutable context;
slot zero of the original condition remains the witness. Every replacement's
arity is checked before expansion, including unused entries. Preflight accounts
for duplicated nodes, structural depth, and canonical bytes including lifted
indices. The output limits are 193 nodes, depth 32, and 256 KiB of bytes.
`SubstitutionError` distinguishes context, arithmetic, budget, and encoding
refusals. The result retains both static lengths and lends a fresh declaration.

`SubstitutionExecution` proves actual successful expansion agrees with intrinsic
lifted substitution. Successful public construction realizes the fresh source
and its checked bytes; the resulting code transports the entire native filled
record. Raw extracted records require explicit scoped-input and replacement
provenance. `SubstitutionPreflight` proves both actual measurement passes
terminate with exact costs when every lifted replacement and the substituted
output fit the budgets. Those costs match the actual expanded tree and its
canonical byte-list length. `SubstitutionEmission` proves the actual emitter
preserves its initial byte prefix and appends that exact canonical list, with
each vector operation bounded. Preflight integration equates the actual emitted
length to the measured byte cost, within 256 KiB. Canonical grammar acceptance
is proved by `Checker.Canonical`, so bounded emission constructs actual byte
validation success. `SubstitutionConstruction` composes complete metadata
validation, those passes, arity addition, and quotation into successful public
construction. Source arity must match the indexed context, both parameter
counts are at most seven, and every lifted replacement and the output fit their
independent budgets. The returned owner lends a realized declaration with the
substituted condition and original lengths. Existing source realization
supplies the source-side premises. Physical allocator success and complete
resource-refusal classification remain separate. Rust properties compare the
actual emitter with the existing printer and test substitution and composition.

## Dependent record bodies

`assignment::Quotation::new` retains an owned checked Boolean quotation and its
static lengths. `record::Program::new` attaches a `record::Body` in the same
scope. Body slot zero denotes the produced condition label; the remaining
slots denote immutable captures. `Body::value` retains an admitted Boolean
source and its actual lowering. `Body::first`, `Body::last`, and `Body::branch`
compose entry expressions with a complete 193-node, depth-32 budget.

`Program::bind(witness, readout, captures)` requires exactly the declared
captures, observes the condition once, and returns an immutable `Record`
borrowing the program, witness, and captures. The caller supplies the witness/readout relation;
world stability remains a separate interpretation premise. `Record::get`
evaluates one bounded entry without allocating the vector, even when its length
is `usize::MAX`. The original witness is retained for empty vectors, and equal
lengths do not erase the label used by entries. No resource authority is consumed.

The actual extracted constructors and evaluator are connected to the existing
intrinsic entry and native record semantics in `Vav.RecordConstruction` and
`Vav.RecordBinding`. `record::Program::substitute` transforms both the condition
and every entry leaf through one capture map. Complete-body preflight checks
the aggregate syntax budget before expansion. `Vav.RecordSubstitution` proves
construction and the whole-record interpretation under capture precomposition.

`record::continuation::Continuation` owns an explicit Boolean empty case and
a checked quotation with exactly two local inputs: the first and last entries
of the same nonempty record. Its `apply` method borrows the record and evaluates
at most two entries; singleton records supply the same entry to both inputs.
The quotation introduces no additional capture context. The record's condition
and body remain responsible for observing the supplied readout and captures.
`Vav.RecordContinuation` connects actual admission and evaluation to this source
meaning and proves that selection commutes with complete record substitution.
Vave's endpoint binding supplies a concrete immutable
snapshot readout. Its extracted continuation interpretation establishes the
separate renewed-authority and outcome contracts; this pure API grants no
execution capability. Vave's owned prepared continuation retains the actual
producer record across every tail outcome.

`owned::continuation::Program` owns that template and consumer together with a
producer argument and a fixed tail operation. The argument is a constant or a
coordinate in the template's capture context. Consuming `Program::capture`
validates and owns the exact input vector; `Captured` exposes immutable views,
evaluates its scoped producer, and binds records without another capture-count
failure. Binding still requires the interpreter to relate its witness and
readout. `proofs/Vav/Vav/OwnedContinuation.lean` proves admission, producer
totality, and canonical binding and selection.

Consuming `Program::substitute(parameters, replacements)` transforms that entire
source through one Boolean capture map. Canonical record substitution validates
every replacement and enforces its existing budgets first. A selected producer
replacement must be exactly a literal or coordinate; a compound term produces
`SubstitutionError::Producer`, even if it computes a constant. Other captures
may use compound terms. Refusal consumes the source. Operations and the exact
closed consumer move unchanged into the result.
`proofs/Vav/Vav/OwnedContinuationSubstitution.lean` connects the extracted
operation to scoped producer substitution and evaluation
under the corresponding actual captures.

## Finite owned sequences

[`owned::sequence`](src/owned/sequence.rs) admits one first invocation followed
by ordered record tails. `Source` retains its input count, `First` and complete
`Vec<Tail>`; `Tail::new` takes an existing checked `record::Program` and closed
record consumer. Each tail selects its argument from its immediate producer's
actual return and the original immutable captures.

`Program::admit(source, max_invocations)` takes an explicit caller budget and
checks the first argument and every tail, including tails behind a stopping
operation. A source always has at least one invocation. A first-only source can
use all eight pure inputs; tail-bearing sources inherit the existing seven
record captures. Admission refusal returns the complete submitted `Source`.
Consuming `Program::capture(values)` requires the exact input count and returns
both the admitted program and supplied vector on mismatch. The resulting source
and captures have immutable accessors; admission supplies no Store authority.

`vave::continuation::sequence` compiles
that `Captured` source with `Prepared::new`. Plan reservation refusal retains
the source and captures. `Prepared::start` initializes receipt storage before
the first invocation; journal reservation refusal retains the prepared borrow
and original attempted Handle. Every later returning preparation error yields
`Progress::Paused` with a consuming `Residual`, preserving the exact unfinished
primitive, saved selection, attempted Handle and complete receipt prefix.
`Residual::resume(store, limits)` accepts fresh operational limits. The caller
cannot replace its source, captures or saved attempted Handle; actual successful
receipts advance the owner. A stale or foreign attempt retains the residual
without promising that its Handle is live.

A paused `Residual` may be read, dropped or resumed on any store with any
limits; dropping it closes nothing. Meanwhile the caller may allocate, use other
resources and stores, and read the resource through a copy of `attempted()`.
Any committed operation on the resource through such a copy raises its
generation, which never falls: a run, one that writes nothing included, an
`advance`, a `close` or a suspension. A refused or uncommitted operation
consumes nothing. `Refused(Stale)` and `Refused(Exhausted)` are permanent for
that residual on its own store. `Refused(Foreign)` is answered before any
generation check and keeps the residual for its own store. `PrefixLimit`,
`TraceLimit` and `Storage` may clear; nothing promises it. A pause writes
nothing: the refused call changes no store, receipt, selection or Handle. A
resume that pauses may first commit calls, which renew the Handle. An exhausted
allowance is no pause: its refusal commits and the sequence stops `Refused`.

Only an `Ok` receipt advances. An entered domain refusal stops with the actual
renewed owner; a fault stops with its committed observations and no owner.
Other-owner calls may occur while paused. Resuming does not replay committed
invocations, roll back writes or implicitly close an owner. The existing
two-call `owned::continuation` and Vave continuation APIs retain their types and
inline receipt behavior. “Finite residual sequences” in
`proofs/Minerva/Minerva/Verification/Vave/README.md` describes the
generated-call contracts and their evidence boundary.

## Sequence syntax

[`surface::Sequence::parse`](src/surface.rs) elaborates one function into an
unadmitted `owned::sequence::Source`. The first parameter is the exclusive
`::vav::owned::Owner`; up to seven immutable `::core::primitive::bool` inputs
follow. Each statement consumes the live owner and binds the next; the tail
expression returns the final owner. The function is syntax, never compiled.

```rust
use vav::surface::Sequence;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let sequence = Sequence::parse(quote::quote! {
        fn run(input: ::vav::owned::Owner, a: ::core::primitive::bool) -> ::vav::owned::Owner {
            let x = input.append(a);
            let y = x.append(x.cursor_is_odd() && a);
            let z = y.refuse_after_append({
                let label = y.cursor_is_odd() || a;
                match [if is_first() { label } else { a }; if label { 3 } else { 0 }] {
                    [] => false,
                    [first, .., last] => first && !last,
                }
            });
            z
        }
    })?;
    assert_eq!(sequence.bound(2).map(|owner| owner.as_str()), Some("z"));
    let _program = sequence.admit(3)?;
    Ok(())
}
```

The operations are `append`, `refuse_after_append` and `fault_after_append`.
The first argument is a Boolean literal or input. A tail argument has one of
two forms:

| Form | Meaning |
| --- | --- |
| A Boolean expression over `owner.cursor_is_odd()` and the inputs | The one-entry record whose label and entry are that expression; the consumer returns the entry. |
| `match [entry; length] { [] => literal, [first, .., last] => body }`, optionally after `let label = condition;` in a block | The record template and consumer as written. |

A length is a literal, or `if label { n } else { m }`; without a `let`, the
branch condition is the label, unnamed. A record with a constant length and no
`let` observes nothing; its label is false. An entry ranges over the label and
the inputs and may test `is_first()` and `is_last()` under `!`, `&&`, `||` and
`if`; these split into record branches exactly as Boolean lowering splits them.
The consumer body ranges over its two entry binders only; `_` leaves one unnamed.

Elaboration enforces the fragment's lexical rules with source spans:

* An owner is consumed once, by the next statement. A consumed owner, an
  unknown receiver and a rebound name are refused.
* A tail observes only the return it consumes: `w.cursor_is_odd()` for an
  earlier owner `w` is refused. This rule is a scope policy, not a semantic
  necessity. Every invocation that returns appends one bit, so the parity an
  earlier owner returned is the consumed owner's parity, negated once per
  statement in between; a tail that named it would denote no program this
  syntax cannot already write. The refusal says which expression to write.
* The readout is observed by the label alone; an entry names the label instead.
* A consumer reads only its two entries. The empty case is a literal.

Every component is built by the existing checked constructors, so the result
has exactly their invariants and budgets. `Sequence` retains the owner and
input names: `bound(i)` names the owner that invocation `i` binds, for reports
on a stage index. `admit(max_invocations)` is `owned::sequence::Program::admit`
on the elaborated source; the invocation bound stays the caller's.

`syntax::BoundedFunction` keeps the 1,024-token, depth-32 and literal limits
and the running operator/branch count of `BoundedTokens::new`, but for one
rule: a `;` directly in a brace group of the item's own stream, or of an
invisible group there, returns the count to its value at that group's opening
brace. Any other `;`, as in the parameter list, an attribute, an array type,
a nested group or an invisible group within the brace group, keeps the count.
Each stretch from the brace or one such `;` through the next, or to the
group's end, thus has the allowance of 64 less the operators before the group:
61 after `fn run(..) -> ::vav::owned::Owner`. Its only parse is `syn::ItemFn`;
its rustdoc says why every such group, not only the body, gets the rule. A
single Boolean function has no operator allowance; the fragment parser bounds
its depth instead. The owner
occupies one of the eight shared signature inputs, so a first-only source with
eight Boolean inputs has no text form; `owned::sequence::Source` still admits it.

`Sequence::admit_named(limit)` retains the function and local owner names along
with the independently admitted source. Call `first.then(second, limit)` to
combine two such phases under a single invocation bound. The normalized Boolean
declarations must match in order. Call `capture(inputs)` on the joined source
to supply one vector in that order. The second phase receives the live owner
returned by the first. Its first invocation becomes a checked one-entry record
tail whose condition reads only a literal or a shared input. The other tails
move unchanged. The two phase positions distinguish names even when both use
the same local or function spelling. A runnable caller is in
`vave/examples/two_phase.rs`.

Elaboration is a frontend. Its agreement with the text is tested natively
against an independent evaluator of the surface forms, and on the store by
`vave/tests/surface.rs`. The proofs listed below concern the constructors
called by the elaborator.

```sh
cargo +1.98.0 test -p vav --test surface --locked
cargo +1.98.0 run -p vave --example surface --locked
```

## Finite families over sequence observations

`sequence_family::Family::new(source, even, odd, max_profile_entries)` borrows
one exact `owned::sequence::Captured` and owns two checked finite codes. It
derives the complete ordered selector rows at false and true using the original
captures, visiting every submitted tail, including unreachable tails. The caller
supplies no profile or compatibility assertion. Equal rows require equal code
widths; distinct rows permit different widths. Codes of equal width may retain
different sum/product shapes.

Construction checks twice the complete tail count for overflow, then checks the
profile-entry allowance before allocating either row. Incompatible widths are
checked after both rows are built and compared. `Refusal::error` identifies the
typed refusal; `into_parts` returns both original code operands. An empty source
profile needs zero entries and still requires equal widths. This allowance counts
stored Boolean entries, separately from code construction budgets and execution
limits. Physical allocation retains the allocator's nonreturn boundary.

`Family::normalize(witness, count, value)` normalizes ordinary supplied data under
the even- or odd-count code and returns a private `BoundNormal` borrowing the
family and witness. Its accessors retain the exact source, witness, supplied count
and actual returned finite index. `decode` uses that same count and code. The API
introduces no arbitrary-normal admission or cross-count transport operation.
The relation between a supplied witness and count remains a caller premise;
the checked family itself derives source compatibility.
`Family::code(count)` exposes that same read-only parity selection for concrete
consumers; its supplied count alone establishes no successful receipt contact.

The example in `vave/examples/sequence_family.rs` uses Vave's concrete
`successful_for_tail(i).family(...)` adapter on actual executions and paused
residuals. The adapter constructs this family from its own exact captured source
and derives the count from invocation `i`'s retained successful resource prefix;
callers supply only the finite codes, profile allowance and payload. Record length
and journal count remain separate. The result retains the exact family, receipt
and producer occurrence through later refusal, fault or store changes, without
granting current authority. The final invocation has no following tail and is
outside this getter's domain.

```sh
cargo +1.98.0 run -p vave --example sequence_family --locked
cargo +1.98.0 test -p vav --test sequence_family --locked
```

## Dependent vector captures

`vector::Environment::new(n, values)` consumes a Boolean vector and checks its
length against the supplied dependent prefix. The immutable owner recovers `n`
from that vector, so it needs no second length field. A mismatch returns
`LengthError { expected, actual }` and consumes the input.

`vector::Program` owns a checked unary quotation. Capturing an environment moves
both owners without copying their storage. `Captured::apply(index)` accepts
exactly the positions below the captured length, even when the body ignores its
input. It reads one entry and evaluates the checked body without allocating or
traversing the vector. An `Application` borrows its exact captured site and
retains the actual index and result. It cannot outlive that owner.

`proofs/Vav/Vav/Vector.lean` establishes admission,
complete environment decoding, exact source interpretation, and the retained
application. Coverage includes every machine-representable finite Boolean
vector in the generated model; it does not guarantee native allocation success.
The site has no protocol authority. Dependent source substitution and integration
of this capture form into effectful continuations remain separate extensions.

## Ordered telescope environments

`telescope::Context` admits a finite sequence of `Field::Boolean`, `Length`, and
`Vector(length_field)`. A vector type must name an earlier length declaration.
Multiple vectors may share that declaration; unrelated lengths remain distinct.
`Environment::new` borrows the exact context and consumes complete candidate
values. It checks the field count, then each value in declaration order. A
vector's actual length must equal its selected preceding length value.

Admission neither allocates nor traverses vector entries. Immutable access
retains every field, including unused Boolean and length values and empty
vectors. Typed errors identify count, kind, and dependent-length mismatches.
`proofs/Vav/Vav/Telescope.lean` proves total admission,
exact success conditions, source/value retention, and a complete decoder whose
vector components have type `Sigma n. Fin n -> Bool`. Rust separately enforces
that the environment cannot outlive its context.

`telescope::substitution::Substitution` admits a projection or literal for every
target field, checking vector types against their substituted length expressions.
Owned application and composition preflight a copied-entry allowance; each
diagonal copy counts separately. Identity and composition preserve complete
values on successful calls, without equating route-specific costs or refusals.
Borrowed substitution views retain complete fields without copying vectors.
`proofs/Vav/Vav/TelescopeExpansion.lean` connects
the extracted operations to reconstruction, substitution, and exact copy costs.

These are first-order field maps. Richer dependent expressions and an effectful
source constructor over complete telescope captures still need their own
formation, substitution, and actual-return interpretation.

## Quiver interpretation of telescope substitutions

`quiver::Telescope` borrows one `potentia::Quiv<&Context>` and one complete
checked `telescope::substitution::Substitution` per generating arrow. Source
and target must be the exact context owners named at that arrow's endpoints;
equal declaration sequences do not satisfy this binding rule. This does not
change standalone Vav substitution's existing declaration-equality policy.
The context annotations supply no invariant outcome/readout classification;
such a classification requires its own checked invariance boundary.

`interpret(path, copied_entries)` retains the exact interpretation owner and
free generator word. The empty word gives a full-field identity. Forward words
compose each generator after the accumulated map. Each intermediate literal
vector occurrence consumes entries from one cumulative allowance. Later
refusal drops temporary maps and leaves borrowed generators intact. This
allowance bounds copied vector entries, not scalar syntax, all work, physical
storage or allocator behavior. Word capacity and copy allowance are separate
operational limits, not equations or absence of a mathematical composite.

`Interpreted::view` borrows the actual input and composed substitution after
checking the exact source owner. Its complete target fields can instantiate
`vector::Program::capture_view`, including dependent length fields unused by
that program. Repeated projections share input values; literal fields borrow
the composed result. The view cannot outlive either owner, and the result
cannot outlive the registered interpretation.

The example uses `PathMap` from the workspace checkout.

```sh
cargo +1.98.0 run -p vav --features quiver --example quiver --locked
cargo +1.98.0 test -p vav --features quiver --test quiver --locked
```

The example expands a macro generator through Potentia's `PathMap` into a
closed dependent vector followed by diagonal substitution, erases a macro
output loop, and evaluates a parsed, quoted, byte-checked Boolean vector
program. Tests also cover reordered independent vectors with equal lengths,
identity, concatenation, three-map composition, invalid field dependencies,
wrong owners/carriers, index refusal and cumulative-budget refusal. Distinct
free paths can interpret equally; this supplies no quotient or faithfulness
claim. Native Rust checks and lifetime compile-fail checks cover the adapter.
Its private iteration helper is also lowered through pinned Charon/Aeneas and
proved to retain the complete map, full typed error and actual residual while
using one entry allowance for composition preflight and charging. The caller
installs that return before propagating refusal. Charging and error wrapping
occur in the helper frame before installation.

An optional native source-contact checker retains the actual argument origins,
returned tuple projections, terminal bindings and selected cleanup syntax.
These are generated-value and source-expression proofs. Native owner/frame
realization, allocator/destructor/unwind behavior and the complete interpreter
fold remain separate obligations. See the Vav proof guide in `proofs/Vav/mod.adoc`.
The existing ordinary free-path nerve does not itself supply directed type
theory judgments.

### Finite interpretation laws

[`quiver_laws.rs`](tests/quiver_laws.rs) exhausts 24 checked generator maps on
`[Boolean, Length, Vector(1)]`: each Boolean image is a projection or literal,
and the dependent length/vector pair is its input projections or a complete
literal vector of length zero, one or two. The suite checks every word through
length three and copy allowance from zero through six against an independent
last-literal-writer oracle. It covers 14,425 words, 100,975 budget cases,
57,073 concatenation cuts, 201,950 complete inputs and 14,750 actual vector
captures, retaining exact source/result owners and first-refusal records.

The suite also checks that construction cost depends on the forward fold's
history: interpreting a one-entry literal followed by two identities copies
three entries, even though a separately interpreted prefix and suffix can
produce the same complete field map at a different cost. These are finite
native checks; they establish neither a general correspondence theorem nor
a physical-allocation bound.

```sh
cargo +1.98.0 test -p vav --features quiver --test quiver_laws --locked
```

## Implementation proof

The two-call owned fragment admits two invocations and a continuation reading
its producer's actual returned cursor. `owned::Program::reindex` substitutes only Cartesian inputs,
including constants and diagonals, and retains that support binding.
Its pinned extraction is proved to preserve admission and the complete
two-call Lean interpretation, including dependent cursor data and stop
branches. Vave prepares and executes this finite fragment
against the Affectio store, with a separate extraction and correspondence lane.
The general signed calculus remains open.

The result-support contract is instantiated in `Desc.Vave.Support`.
A fixed dependent pair records two supported endpoints, with the second indexed
by the first actual state and cursor-selected request. The proof retains both
generated invocations, selector correspondence, resource identity, and framed
ownership, with the exact ordered trace. A second startup refusal retains the
supported first endpoint and its committed trace. The native dispatcher
continues to return its existing result; the pair is relational evidence, not
a new runtime result or decoder.

A counterexample over the dependent interpreter gives the same successful
erased execution two different Boolean payloads. General result reconstruction
therefore needs retained data or explicit decoder/quotient and selector laws.
The existing terminal-cursor uniqueness theorem cannot supply that contract
for arbitrary dependent families.

Pinned Charon/Aeneas extraction imports the actual `core.rs` lowerer and
`encoding/check.rs` byte matcher through `proofs/Vav/root.rs`. Both generated
computations share one term type. The `Vav` library proves lowerer totality,
parameter-scope preservation, Boolean meaning preservation, and a bound of
three target nodes per source node.

Six checker laws establish the exact byte cap, ASCII whitespace classification,
size and arity refusals, and acceptance/trailing-input conditions on the cursors
returned by the generated matcher. Ten further laws prove that its scanners,
index traversal, and recursive term matching return while preserving the exact
input bytes and bounded, monotone offsets. The top-level validator always
returns a domain result for every finite generated term; acceptance retains
the actual returned cursor path. Generated-model termination makes no native
stack sufficiency claim for arbitrary trees.
Independent byte-list relations now characterize maximal whitespace and
lowercase runs. Scanner equivalence laws prove their exact endpoints. Token and
literal matching are equivalent to the corresponding lexical and literal
grammar, including separators, exact token bytes, and returned offsets. Literal
validation is equivalent to the byte cap, matching arity, literal spelling, and
a maximal whitespace suffix through the end of the original input.
Index-loop proofs characterize exactly the expected successor count around
`fzero`, and parameter-term proofs include the outer `param` syntax. Parameter
validation has the same full-input characterization as literals. These laws
preserve the accepted whitespace rules; parameter scope still comes from
admission and lowering. `TermSpells` adds branch children in their exact order;
`validate_term_iff` proves structural recognition in both directions for every
finite generated term, including full input consumption. `checked_lowering`
combines actual lowering and validation success on that same term with scope,
the node bound, and source/target meaning equality.

The indexed Lean bridge constructs `Term arity` from a scoped extracted term,
retaining each parameter's exact numeric value in `Fin arity`. Its canonical
encoding relation preserves constructors, node counts, and evaluation under
agreeing environments. Every source valuation supplies a finite environment
in declaration order. Spelling equivalence preserves the original bytes and
exact endpoints. `checked_indexed_lowering` combines these results for actual
lowering and checking successes, indexing its subject by the submitted arity.
It now follows from `CheckedLowering`, whose data field constructs that exact
indexed term without choosing a proposition's existential witness. The type
retains the source, scope, term, arity, bytes, and actual successful-call equations.
Its transport laws preserve data-bearing witnesses over indexed syntax across
checked results for the same subject. This success-only type does not package
checker refusals, outer failures, divergence, or returned cursor state.
`CheckedLowering.validate` and `CheckedLowering.lower` compose the actual
generated calls using the existing dependent-certification primitives, returning
the checked subject as data. Their erasure laws preserve the returned term,
exact domain error, outer failure, and divergence. The successful result can
carry further data-bearing witnesses. This composition is defined in Lean;
it does not add a Rust runtime entry point or a proof-checking capability.
The subject is a Lean value; identifying the value Agda elaborates remains
separate. Ninety exact axiom guards in `Vav.Proofs`, `Vav.Checker.*`,
`Vav.Indexed`, `Vav.Contract` and `Vav.Certified` pin what `#print axioms`
reports for the exported theorems and checked-subject data definitions. In
Lean 4.31, `#print axioms` can omit axioms of imported declarations; across the
repository 70 guard sites are affected, all through an inductive type's
constructors, and none of the omitted axioms is `sorryAx`. A bounded
Verus comparison in `proofs/Vav/checker/README.md` also consumes the runtime
source bytes. Its literal soundness obligation remains unproved.

Rust parsing, compilation, extraction adequacy, printer representation, and
cross-prover value correspondence remain assumptions. Agda's `Encodes` theorem
concerns mathematical values; Agda contracts concern the generated function.
No production capability or assurance claim follows from admission.

Cubical carries the same ownership discipline through its complete module and
file artifact: opaque checked values retain the admitted declaration and exact
source, with owned generated text or immutable borrowed candidate text. Source
identity, full-module layout, and term encoding remain separate checks; these
values do not represent successful Agda proof checking.

```sh
cargo +1.98.0 test -p vav -p belle -p issy --features belle/frontend,issy/macros,issy/cli --locked
cargo +1.98.0 clippy -p vav -p belle -p issy --all-targets --all-features --locked -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo +1.98.0 doc -p vav -p belle -p issy --features belle/frontend,issy/macros --no-deps --document-private-items --locked
python3 issy/verify.py
proofs/Vav/extract.sh
proofs/Vav/verify.sh
```

Issy provides the `#[issy::settle]` macro through Belle, and its `cli`
feature provides the `issy settle emit` command. New Vav fragments
require concrete representation relations and admission boundaries before
adding lifting or lowering APIs.

## Fixes made during 0.2.0 development

These corrected states that were never published, so the changelog does not
list them.

- `syntax::BoundedTokens::statements`, an earlier form of the statement rule,
  was replaced by `syntax::BoundedFunction`, whose only parse is `syn::ItemFn`,
  the grammar its statement rule is checked against. A statement's allowance is
  64 less the operators before its brace group, not 64.
- A `;` directly in a brace group of the item, whether the body or a const
  argument or macro in the signature, returns the operator count to its value
  at that group's opening brace; any other `;` keeps it. Any `;` at the first
  group level restarted the count from zero: one in an array type, an
  attribute, the parameter list or an invisible group in the body, and one in a
  const argument dropped what was open before it, so nested generic arguments
  could hold 921 counted productions open and need about 20 MiB of parser
  stack.
- Parsing admitted input was documented as safe on 512 KiB of stack. The
  largest admitted streams need about 2.8 MiB, measured on aarch64-apple-darwin;
  admission still runs on any stack, and every entry that runs syn now names
  `syntax::PARSER_STACK_BYTES` as its caller's obligation.
