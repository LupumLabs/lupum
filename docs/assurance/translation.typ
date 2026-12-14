#import "../lib/document.typ": guide, source, note, status
#show: guide.with("From Rust to Lean", "What a theorem about translated code says about the code")

Part of the proof tree is not about abstract models. It is about functions of
the shipped code, translated into Lean by tools and reasoned about there.
This chapter says what such a theorem means, what it assumes, and one thing
the translation loses that changes how some statements must be written.

= The route <route>

Two public tools do the translation. Charon reads a Rust crate and produces a
simplified form of selected functions. Aeneas turns that into a pure
functional program in Lean: borrows become values passed in and out, loops
become recursive functions, and an operation that can fail returns a result
that says so. The output is ordinary Lean. Theorems about it are ordinary
theorems, for all inputs.

The repository keeps the generated files, the versions of the tools that
produced them, and a way to regenerate them and compare.
#source("proofs/MinervaExtract/README.md", [The translation guide]) has the
details for each translated function.

= What transfers <transfer>

A theorem about the translation of a function `f` is not yet a theorem about
`f`. It transfers only under premises, and the translation guide states them:

- the tools translate faithfully;
- the recorded patches to the generated files keep their meaning;
- every hand-written model of a library function the code calls is adequate.

Each claim names any further premises it needs.

The premises are trusted, not proved. Confidence in them comes from evidence
of other kinds that the ledger records beside each claim: property tests and
bounded model checks of the Rust function, the conditions under which it is
run, and the premise that clients reach it only through the public interface.

Read what a transferred theorem says with care. Where a claim rests only on
"if `f` returns normally, the translation returns the corresponding value",
the conclusion is partial correctness: whenever `f` returns, its result has
the property. It says nothing about a panic, an abort or a run that never
ends. A refusal that `f` reports as an ordinary value, an `Option` or a
`Result`, is data, and theorems speak about it like any other result.

= What the translation loses <loses>

Rust has privacy and ownership. A client of a store cannot build a handle
from integers, because the handle's fields are private, and cannot duplicate
the store, because it is not `Clone`. Neither restriction exists in the
translation. In Lean a handle is a record of numbers that any term can
construct, and any value can be used twice.

This does not weaken a _safety_ theorem. A statement that holds for every
Lean value holds in particular for the values a Rust client can produce; it
quantifies over more than it needs, which is harmless.

It does change _equivalence_ statements. "These two implementations cannot be
told apart" is a statement about all clients, and over all Lean terms it is
too strong to be true of anything interesting: a term that forges a handle,
or reads a private field, tells apart implementations that no Rust client
could. Such a statement would have to quantify over _programs of a client
language_ instead: a small syntax of operations that a real client could
perform, interpreted over the translated store, with handles obtained only
from the store. The proof tree already has interpreters of that kind for
schedules of store operations.

#status("Open", [Proposed, not yet adopted: safety and correspondence
theorems quantify over every value; equivalence and refinement theorems over
a translated store quantify over programs of a first-order client syntax.])

= A model of the question <model>

The clearest account in the repository of what a restricted client can and
cannot observe is not about a translated store. It is about a small abstract
machine built to isolate the question: names that a client can forge beside
authority that it cannot.
#link("../mathematics/one-shot/index.typ")[The one-shot machine] is that
model, and its main theorem characterises what clients observe. Its proof
never inspects the client's code.

#status("Open", [No equivalence theorem is stated over a translated store.
The machine's theorem is about the machine.])
