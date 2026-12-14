# Belle: notes and evidence

This is repository documentation for the `belle` crate. It holds the material
that the crate README carried before the 0.2.0 release: the detailed grammar
and admission rules of each frontend, the kernel and proof-term contracts, the
finite-model interpretation, and the evidence behind them. Paths such as
`proofs/Issy/README.md` name files in this repository; their commands run from
a checkout. The shared [design philosophy](DESIGN.md#design-philosophy) sets
out how context, generated code and checked evidence should fit together.

Belle implements Issy's bounded logic and Isabelle-like frontend for Vav. The
`issy::issy!` entry point emits admitted Boolean definitions and expressions
with names from the caller's Rust scope. Structured Isar proofs are supported
separately through `issy::post` and the external compiler-linked verification
pipeline. Vav owns program admission and the existing semantic fragments;
Belle does not implement a general Isar prover.

The default crate implements a bounded implicational foundation with `no_std`
and `alloc`, without production dependencies. The optional `frontend` feature adds
token admission and Boolean elaboration through Vav. A bounded certificate
decoder admits untrusted transport candidates. These boundaries have no I/O
or prover capability. “Pinned Isabelle contact” in `proofs/Issy/README.md`
describes the native controls and Lean replay for one exported packet.
[Proof terms](#proof-terms) retain checked derivations over explicit slots. The
general proof grammar remains future work.

## Macro entry point

The `issy` crate re-exports the macro; import `issy::issy`:

```rust
use issy::issy;

issy! {
    definition choose (condition :: bool) (value :: bool) where
        if condition then value else False
}

fn main() {
    let enabled = true;
    let ready = false;
    let allowed = issy! { term if enabled then ready else False };
    assert_eq!(allowed, choose(enabled, ready));
}
```

`term` uses Boolean identifiers directly from Rust's lexical scope. Rust checks
their types; the macro never inspects their runtime values. Each identifier
occurrence has its own Vav input position, preserving distinct macro hygiene
contexts even when spellings agree. At most eight occurrences are admitted.
Boolean copies are evaluated in source order, including unselected branches;
calls, field access, dereferences, and other effects are outside this grammar.
The expansion adds no runtime parser, interpreter, allocation, or proof object.
Identifier tokens use at most 64 UTF-8 bytes, including any `r#` prefix.
Belle checks the reserved spellings `definition`, `where`, `if`, `then`,
`else`, `True`, `False`, and `bool` after stripping `r#`.

This is source admission, not proof of a user-specified proposition. The macro
does not invoke Isabelle or another external process. General proof capture and
effect analysis need a separately justified connection to the Rust source.

## Frontend

### Isar source text

`belle::isar::lex` admits a bounded outer-token profile directly from UTF-8 text,
independently of the Rust-token macro grammar below. Tokens retain original byte
ranges, spelling, comments, and whitespace. Content is separate: CR/CRLF normalize
to LF, quoted escapes decode to bytes, and encoded cartouches retain nested
content. Decimal escapes may produce non-UTF-8 bytes. The lexer does not expand
editor Unicode abbreviations or resolve Rust identifiers.

The fixed commands are `definition`, `lemma`, `theorem`, and `term`; minor keywords
are `where`, `::`, `:`, `=`, `(`, and `)`. Identifiers are ASCII, including trailing
digits, underscores, and primes. Longer identifiers and symbolic tokens take
precedence over keyword prefixes. Quoted strings, backquoted strings, nested
`(* ... *)` comments, and encoded `\<open>...\<close>` cartouches follow the pinned
Isabelle2025-2 lexical rules. Numbers, qualified names, schematic/type variables,
and control antiquotations are outside this initial profile. Non-whitespace ASCII
control bytes are refused. Embedded text is
opaque, so those forms may still occur inside strings or cartouches.

Source size is capped at 16 KiB before allocation, tokens at 4,096 including
trivia, and comment/cartouche nesting at 64. Refusals distinguish malformed input,
unsupported syntax, and exhausted budgets. Acceptance grants no command meaning,
well-typedness, theorem, or execution permission. This adds no macro syntax.

`proofs/Issy/check-isar-lexing.py` compares token kinds, decoded content, and
original byte ranges against Isabelle's strict lexer with the same explicit
keyword table. The corpus includes all 256 decimal escapes and separates malformed
input from valid Isabelle syntax excluded by the profile. This is lexical
compatibility with a fixed profile, not a parser for arbitrary Isabelle theories.

`belle::isar::parse_statement` recognizes one named `lemma` or `theorem` header:

```rust
fn main() {
    let header = belle::isar::parse_statement(r#"lemma stable: "after = requested""#).unwrap();
    assert_eq!(header.name().raw(), "stable");
    assert_eq!(header.proposition().content(), b"after = requested");
}
```

The binding is an unqualified ASCII identifier excluding the pinned Pure keyword
inventory. The proposition is one quoted string or encoded cartouche. Original
source and component ranges remain available. Assumptions, fixes, attributes,
multiple propositions, proof commands, and trailing commands are refused. The
entire source is lexed before parsing, so lexical refusal takes precedence.
A parsed header opens an obligation; its opaque proposition may still be ill-typed.
This API does not create `belle::Theorem`, evaluate a proof, or resolve Rust names.

The same comparison script checks the accepted command, binding, and proposition
against Isabelle's short-statement parser with the actual Pure keyword table,
and checks every reserved Pure identifier. Additional keywords in imported or
user-defined theories require a different context; this is not a universal Isar
parser. `belle::isar::parse_obligation` extends the header envelope with an
optional `proof` or `by` body retained verbatim. `issy::post` uses this envelope
to carry the statement through compiler metadata. Before emission, it refuses an
identifier in the proposition or proof body that is `returned` or starts with
`entry_` or `final_` but names no observation of the annotated signature. The
refusal gives the byte offset and the offered names. This scan uses the lexer's
identifier rule, only refuses, and grants nothing. The external verifier derives
observations, proves execution correspondence against Aeneas in Lean, and asks
Isabelle to check the property and permitted proof body in that context. Neither
parser establishes inner typing, proof validity or Rust name resolution.

Belle owns bounded annotation syntax and its hygienic Rust emission. Compiler
type interpretation belongs to Horatio and the proof pipeline. See “Capturing
Rust context” in `issy/ASSURANCE.md` for the supported observations.

### Rust-token elaboration

Enable `belle`'s `frontend` feature to use `belle::frontend::Definition::parse` with a
`proc_macro2::TokenStream`:

```rust
use belle::frontend::Definition;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let definition = Definition::parse(
        "definition choose (condition :: bool) (value :: bool) where
           if condition then value else False".parse()?,
    )?;
    assert_eq!(definition.program().arity(), 2);
    let _rust_function = definition.rust();
    let _vav_program = definition.into_program();
    Ok(())
}
```

The initial program grammar is:

```text
input      := definition | "assert" definition | "term" expression
definition := "definition" identifier binder* "where" expression
binder     := "(" identifier "::" "bool" ")"
expression := "True" | "False" | identifier | "(" expression ")"
            | "if" expression "then" expression "else" expression
```

Identifiers use Rust token spelling, including raw identifiers, and are at most
64 bytes, including any raw prefix. Expression and control keywords are reserved; `term` and `assert` may still name a definition
or parameter. Vav resolves names with its existing
raw-identifier/NFC rules, refuses duplicate or unresolved binders, and admits at
most eight Boolean parameters in declaration order. Every branch is checked.
Unsupported commands, proof forms, types, expressions, and trailing tokens are
refused; this is an opinionated frontend, not an Isabelle theory-file parser.

The shared Vav budget bounds tokens, groups, operators/branches, and literals
before recursive parsing. Belle also caps expression depth at 32, including
parentheses; generated Rust must pass Vav's own syntax and semantic budgets.
Errors distinguish token-budget, Belle-syntax, and Vav-admission failures and
retain spans for a calling macro. Tokenization and source allocation precede
this API; a file frontend must bound bytes before tokenization.

`Definition` retains the admitted syntax and corresponding Vav program with no
mutable access. Its Rust projection uses fully qualified Boolean types and
retains identifier source locations. Local bindings and references share one
macro hygiene context to match Vav's spelling-based resolution; the function
name retains its original hygiene. `into_program` transfers ownership into existing
Vav quotation, vector, and record APIs. The module rustdoc demonstrates direct
Boolean application. This `Definition` frontend does not implement generic closure
capture, general Isabelle emission, or public proof/certificate status. The
separate postcondition verifier admits bounded shared scalar `Fn` environments
from compiler metadata. The macro uses `belle::frontend::expand`, which also admits
bounded `term` expressions through Vav before emitting Rust lexical captures.

A parsed Belle definition can also be evaluated without quotation or a vector
capture: `definition.program().lower().apply(&inputs)` accepts exactly its declared
Boolean inputs. This uses Vav's extracted evaluator; it does not invoke a prover.
It provides the execution operation needed for bounded assertion checking, but
an individual result is not a universal proof of the definition.

`belle::frontend::contract` backs `#[issy::settle]`. `Declaration::parse` admits
an Agda contract (`module`, `predicate` and `proof`) on a function in Vav's
closed Boolean fragment, and `Declaration::agda` writes its Agda obligation.
The attribute and function share one `vav::fragment::bound`, and Vav's fragment
parser reads the function without syn, in recursion bounded to 32 levels; the
expansion adds the type check to the function's own tokens. Compilation
settles admission only; the named proof is settled by an explicit
Agda run on the obligation that `issy settle emit` writes.

## Compile-time universal Boolean assertions

```rust
use issy::issy;

issy! {
    assert definition reflexive (value :: bool) where
        if value then value else True
}

fn main() {
    const CHECKED_VALUE: bool = reflexive(false);
    assert!(CHECKED_VALUE);
}
```

`assert definition` emits a private `const fn` and an anonymous constant that
calls it on every Boolean valuation. Rust checks these calls during compilation,
even if the function is never called by the consumer. There is one case for zero
parameters and at most 256 for eight parameters, including unused ones. Slot zero
varies fastest. A false result fails compilation. With `core`'s own `panic!`,
the error gives the definition name and actual assignment, such as
`Belle assertion bad failed: value=false`; if a stand-in `panic!` returns, the
path-free index check still fails it, without the assignment.

The assertion establishes universal truth of this emitted, admitted pure Boolean
function under Rust's constant-evaluation semantics. It adds no runtime checks,
allocation, interpreter, or proof objects. It does not assert a proposition about
surrounding Rust or capture runtime values. `definition` and `term` retain their
existing behavior. `Definition::parse` still parses ordinary definitions;
`belle::frontend::expand` handles the additional assertion command.

The complete generated function is checked, rather than accepting a semantic
truth table as evidence for its Rust emission. The macro's finite case generator,
Vav admission, and Rust compiler remain trusted by the native assertion. The
pinned extraction fixture additionally proves `Issy.Emitted.assertion_return`
for its actual expanded caller in Lean. This is one concrete caller theorem,
not a generic proof of the case generator, parser, or compiler, and it does not
add assertions to Issy's separate implication theorem kernel.
The lane's recorded hashes in `proofs/Issy/emitted/emission.json` lag their
sources; they are renewed only by a pinned Aeneas run, which has not been made
on the current tree.

For a per-definition theorem about the actual expanded caller, the repository's
development runner `proofs/Issy/check-assertion.py` accepts an ordinary Belle
definition in a file and writes to a new directory outside the checkout. It applies
`assert definition` through the production macro, extracts its actual caller,
and generates a Lean theorem for all zero through eight Boolean arguments.
No hand-written fixture or caller-visible evidence type is needed. See
“Per-definition assertion proofs” in `proofs/Issy/README.md` for pins, name
handling, artifacts, and trust boundaries.

“Exact emitted definition” in `proofs/Issy/README.md` also describes an
extracted cell mutation. A scoped Belle expression selects a Boolean,
then the existing Vav/Vave operation replaces one borrowed field. Its Lean
contract preserves the previous value, proves the actual stored value, and
retains an arbitrary untouched frame. Two further callers prove sequential
state flow and a typed Rust error after mutation, reusing the single-call theorem.
These are extracted effectful caller proofs;
the macro itself keeps its pure Boolean scope and adds no runtime proof objects.

The “Compiler-linked contract context” section of `proofs/Issy/README.md`
describes how Horatio derives entry, return, and final-state observations from
Charon's postcondition links. Lean checks the resulting obligation against an actual Rust
mutation and predicate. The public `issy::post` attribute now
elaborates a nearby property into that context. Authors name the return value and
use `old(parameter)` for entry observations; no predicate argument wiring or
runtime proof objects are needed. This bounded Boolean authoring profile is
separate from the existing `issy!` grammar. The verifier described in
“Postconditions on submitted Rust” in `proofs/Issy/README.md` checks a
submitted standalone Rust function, compares annotation-disabled and
annotation-enabled LLBC, and publishes the actual Lean theorem with its axiom
boundary. Isar annotations additionally support the admitted U32 Result/cell
profile and symbolic named-helper composition. Their properties are checked by
Isabelle; the interpretation adapter between the two provers remains trusted.
The U32 profile also admits a second `&mut u32`: the statement then observes
`final_<first>` and `final_<second>` in parameter order, and a closure predicate is
refused. The Boolean profiles keep at most one cell.
The Isar outcome profile admits `bool`, `u32`, `Option<u32>` and
single-identifier named input types with a named return. Its signature has
no `&mut` input. Its linked predicate observes entry values and `returned`.
In every profile the linked predicate copies each observation type as the
signature writes it, names `Ok` and `Err` through the signature's `Result`
path and returns the bare `bool`, so the expansion writes no `::core` path;
the original statements get their own block. The outcome checker targets the
lifecycle `protocol::dispatch` fixture. See “Postconditions beside Rust”
in `issy/ASSURANCE.md`.

## Certificate transport

`belle::certificate::decode` borrows a complete packet of at most 266 bytes and
returns a `Candidate` with the exact quotation, sender-declared arity, and four
ordered Boolean outcomes. Version one has `ISSY`, version byte `1`, arity byte,
quotation-length byte, quotation bytes, and `ff`, `ft`, `tf`, `tt` outcome bytes.
Only `0` and `1` encode Booleans. Missing fields, unknown versions, malformed
outcomes, and trailing input produce typed, bounded errors.

A candidate grants no proof status. “Bounded certificate transport” in
`proofs/Issy/README.md` connects the production decoder to the selected Vav
quotation and local Lean replay. The checked model retains the actual packet and decoded candidate;
external prover provenance and native translation adequacy remain separate.

## Implication kernel

```rust
use belle::{Formula, Theorem};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let p = Formula::parse("P")?;
    let identity = Theorem::assume(p.clone()).introduce(&p)?;
    assert!(identity.hypotheses().is_empty());
    assert_eq!(identity.conclusion().to_string(), "(P ==> P)");
    Ok(())
}
```

The grammar is `proposition := primary ["==>" proposition]`, with
`primary := identifier | "(" proposition ")"`. Identifiers match
`[A-Za-z][A-Za-z0-9_]*` and are case-sensitive. Whitespace is ASCII space,
tab, CR, or LF. Parentheses override right associativity. Comments, Unicode
spellings, commands, schematic variables, quantifiers, and object-logic
connectives are refused. This is Issy syntax inspired by Pure implication,
not an Isabelle source-file parser.

`Formula` retains only admitted immutable syntax and its resource measures.
`Theorem` has no public raw constructor: assumption retains its premise,
introduction discharges a structurally equal hypothesis (or weakens when
absent), and elimination checks the exact premise before merging contexts.
Contexts retain distinct hypotheses in first-occurrence order. An open theorem
is conditional evidence, not a closed proof. Assumptions are reusable logical
hypotheses; they are not Vav affine resources or execution authority.

Admission caps source at 16 KiB before scanning, identifiers at 64 bytes,
expanded formula trees at 255 nodes and depth 32, and parser recursion at
64 frames. Canonical output is at most 9,081 bytes and parses at these limits.
A theorem retains at most 32 hypotheses plus one conclusion. Rule operations
borrow their inputs; refusal preserves them. Diagnostics report typed reasons
and byte positions without retaining source. The caller owns source allocation
and the number of retained values; allocator failure is not a domain refusal.

The repository's Lean development supplies
intrinsic derivations with typed hypothesis positions, capture-avoiding
substitution, and a Type-valued witness interpretation. Equal formulas may carry
different witnesses; binder introduction preserves that distinction. A separate
embedding reuses the existing intuitionistic Kripke soundness proof.

The pinned extraction described in `proofs/Issy/README.md` reaches the production
inference operations. Correspondence now covers canonical node/depth measures,
ordered context filtering/union, exact inference refusals, model totality, and
logical sequent preservation over successful call histories. Certified formula
application separately attaches supplied derivations to the exact returned
consequent and preserves both result layers. Parser admission and native
primitive/translator adequacy remain separate obligations. `Theorem` still
retains no proof trace; `Term` below does. Logical contraction does not identify
data witnesses.
General dCBPV elaboration and Vav proposition conversion are not implemented.
The explicit Isabelle runner remains a separate development tool.

A separate exact-subject lane compiles and extracts the two-input selector
emitted by Belle. Its generated function agrees with Vav's checked quotation,
local replay, and complete record continuation. The lane rejects changed
projections and quotation metadata before adopting artifacts. This is one
emitted-definition contract; general frontend and native translation
correctness remain separate obligations. The repository checks these lanes
with its own Rust and Lean runners.

## Proof terms

```rust
use belle::{Formula, term::Term};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let p = Formula::parse("P")?;
    let scope = [p.clone(), p];
    let identity = Term::variable(&scope, 0)?.introduce()?;
    let constant = Term::variable(&scope, 1)?.introduce()?;
    assert_eq!(identity.conclusion(), constant.conclusion());
    assert_ne!(identity, constant);
    assert_eq!(identity.erase(), constant.erase());
    Ok(())
}
```

A claim built on a `Term` records which occurrence it depends on, not only which
formulas, and its erasure to a `Theorem` is one-way.

`belle::term::Term` is a checked derivation over an ordered scope of de Bruijn
slots. Slot zero is the newest binder. `variable` selects a slot, `introduce`
binds slot zero, `eliminate` applies an implication in the same scope, and
`instantiate` replaces slot zero with a term in the remaining scope without
capture. The tree is private, so these four constructors are the only way to
build a term. Equality is alpha-equivalence. A scope holds at most 32 slots and
a term at most 255 nodes at depth 32; conclusions obey the formula budgets.
Refusals are typed `belle::term::Error` values and leave the inputs unchanged.

`Term::erase` replays the term with `Theorem::assume`, `Theorem::introduce`, and
`Theorem::eliminate`, so `Theorem` keeps its three-rule boundary. Its public
signature returns `Theorem` with no typed refusal; an inner rule refusal reaches
the existing `unreachable!` panic branch. A successful replay has the same
conclusion and hypotheses contained in the term's scope.
Equal formulas merge and introduction discharges all of them, so the theorem
does not show which slot the term used. The scope and tree budgets alone do not
establish erasure totality: substitution can create internal contexts larger
than the root scope. The maintained native binder test includes a 46-slot
internal context and erases successfully.

“Scoped-term feasibility probe” in `proofs/Issy/README.md` describes extraction
of this module and checks constructor and substitution correspondence with
the intrinsic Lean derivations. Erasure and equality are not roots of that
detached probe. The maintained named-formula capture includes erasure and the
four constructors. Its constructor correspondence preserves structural typing
and admission of every scope entry from actual successful calls with admitted
scopes and typed inputs; shifting and replacement cover arbitrary binder
prefixes. Successful erasure then supplies the returned theorem's kernel history.

## Named finite-model interpretation

Enable Belle's `intuit` feature to interpret an admitted formula or existing
kernel theorem in an explicit finite information model:

```toml
belle = { version = "0.2.0", features = ["intuit"] }
```

```rust
use belle::{Formula, interpretation::{Frame, Limits, Model, Node, Subject, Truth, Vocabulary}};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let limits = Limits { worlds: 2, atoms: 1, nodes: 1, cells: 4, work: 100 };
    let vocabulary = Vocabulary::new(&["P"], limits)?;
    let frame = Frame::new(2, &[true, true, false, true], limits)?;
    let model = Model::new(vocabulary, frame, &[false, true], limits)?;
    let p = Formula::parse("P")?;
    let mut nodes = [Node::Top];
    let interpreted = Subject::Formula(&p).interpret(vocabulary, &mut nodes, limits)?;
    let answer = interpreted.query(model, 0, limits)?.evaluate(&mut [false; 2], limits)?;
    assert_eq!(answer.truth(), Truth::Neither);
    Ok(())
}
```

`P` is absent now and true at an accessible future, so neither `P` nor its
intuitionistic negation is forced now. If it is absent throughout the future cone,
the answer is `NegationForced`. A checked `P ==> P` theorem is `Forced` in both
models. These classifications are relative to the supplied complete table;
connecting the table to external executions requires coverage and identity evidence.

Vocabulary names are unique, ordered, case-sensitive Belle atoms. Both the model
and interpreted subject retain those names, so equal-size swapped vocabularies
are rejected. Lowering follows the actual immutable formula tree without a string
round trip. `Subject::Theorem` retains every open hypothesis in kernel order and
lowers them before the conclusion in one DAG. `required_nodes()` sizes the caller's
node buffer; `Query::required_cells()` sizes evaluation scratch. Returned answers
retain the exact source, model, world and each hypothesis's forcing classification,
and remain usable after scratch reuse.

An open `P ⊢ P` with an absent premise reports `Premises::Unmet` and still evaluates
the conclusion. `Satisfied` means every premise is forced; `Empty` means there
are no premises, including for unproved formula syntax. Interpretation adds no
kernel rule or theorem constructor and grants no execution capability.

Vocabulary validation, whole-subject lowering, frame/model validation, query
binding and evaluation each receive an explicit allowance. Lowering charges each
source node, atom-name lookup comparison and emitted-node validation. Evaluation
uses one allowance for all DAG nodes, the conclusion and every premise: Intuit's
normal charges, then one inspection per hypothesis and one all-world scan for each
unforced hypothesis. No work or node limit restarts per hypothesis. Short storage,
exhausted work and incomplete results produce refusals, with no partial judgement.
`Error::Bridge` identifies named-source validation failures; `Error::Intuit`
identifies finite-model or world rejection; `Error::Refused` and evaluation's
`Refusal` identify resource shortages. Intuit's scratch-prefix behavior applies;
excess storage remains untouched. Bounded hypothesis lists and unknown-atom
diagnostics allocate.

The correspondence in `proofs/Minerva/Minerva/Verification/Belle/README.md`
connects successful `Subject::Formula` and `Subject::Theorem` returns in the pinned
Charon/Aeneas model to their Intuit meanings. Under source-cache validity and
occurrence-local String conversion, it retains the source, vocabulary, exact
ordered hypothesis roots and postorder segments, conclusion meaning, untouched
storage tail and aggregate work. Empty hypotheses are covered. The formula
specialization supplies the premise of the existing two-column observer and
followup proofs. The theorem forcing adapter additionally requires canonical
`Issy.SequentValid` for the exact transported source; it derives a consistent,
possibly noninjective atom renaming and applies Issy soundness. Successful
interpretation of arbitrary generated theorem records supplies no derivability.
Selected successful `assume`, `introduce` and `eliminate` histories now establish
that exact canonical sequent validity. Their complete captured results also
transport inner rule errors, outer failure and divergence. Interpretation uses
the dependency capture; kernel operations use a second strict local capture of
the unchanged source, also selecting scoped construction and erasure. Under
exact formula, slot and cached-rule admission, actual successful `Term::erase`
constructs a history for the returned theorem, preserves its advertised
conclusion and justifies every hypothesis in the supplied scope. That history
supplies the same interpretation forcing proof. The constructor layer derives
that structural admission from actual successful variable, introduce, eliminate
and instantiate calls with admitted scopes and typed inputs, including unused
binder heads. The concrete implication-chain example derives its admission from
eight actual calls. Erasure totality, theorem cloning, total interpretation
refusal behavior, and native translation, allocation, borrow and stack adequacy
remain separate.

The default kernel remains independent of Intuit and supports `no_std`. The optional
bridge also supports `no_std` with Belle's existing allocation requirement. The
`intuitionistic` example of the `issy` crate constructs
`[Q -> R, P -> Q] |- P -> R` through scoped instantiation and erasure, compares
it with the direct kernel derivation, retries a work refusal on the returned
buffer, and distinguishes satisfied hypotheses from unmet hypotheses whose
conclusion is negated or neither forced nor negated. It also supplies valuation columns using
actual macro-generated functions and demonstrates persistence rejection.

The [design and progress notes](DESIGN.md) record the macro direction, trust
boundary, verification status, and next slice.
