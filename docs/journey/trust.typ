#import "../lib/document.typ": guide, source, note, status
#show: guide.with("What you may rely on", "Three kinds of guarantee, and how to tell them apart")

A library for replicated state makes promises that are hard to test from the
outside: that replicas converge, that nothing delivered is lost, that an
identity is never reused. This chapter says what kinds of promise Minerva
makes and how strong each kind is. The short version: a claim is as strong as
the thing it quantifies over, and Minerva tries never to let that thing change
between the proof and the sentence that reports it.

= What is refused once <types>

Some mistakes are refused at one boundary and cannot be expressed after it. A
`Dot`'s counter is nonzero by type: zero is refused where a raw coordinate
becomes a `Dot`, and no later code has to consider it. A `Retired` claim is
built only by the tracker that computes it or by `Retired::trust`, whose name
says the caller vouches for it. Types such as `Dot`, `DotSet`, `Retired` and
`VersionVector` keep their fields private, so their values come only from
constructors that check them. The crate forbids `unsafe`, so these facts are
not conventions.

Read this kind of guarantee as a smaller world. Later guarantees speak about
values that exist, and the values that would break them do not.

= What is exercised <tests>

Most behaviour is exercised by tests of several kinds, each with its own
reach.

- _Property tests_ draw many inputs from generators shaped like real use and
  look for a counterexample. They speak about the inputs drawn.
- _Fuzzing_ feeds byte strings to the decoders, and tapes of operations to
  the stores, and looks for a panic, a broken round trip or a broken
  convergence law. It speaks about the inputs explored.
- _Bounded model checking_ takes a function and a bound and covers every input
  within the bound. It speaks about the real function, up to that size.

None of these is a proof for all inputs. They run on the shipped code itself,
which no proof about a model can replace.

= What is proved <proofs>

Three kinds of proof exist.

- _Proofs about the source._ A few pure functions of the shipped code carry
  contracts that a deductive verifier for Rust discharges. These are about
  the function itself, for all inputs.
- _Theorems about translated code._ Selected functions are translated from
  Rust to Lean by tools, and properties of the translation are proved for all
  inputs. Such a theorem is about the translation. It transfers to the Rust
  function under stated premises, which
  #link("../assurance/translation.typ")[the chapter on translation] spells out.
- _Theorems about models._ Much of the mathematics is stated over abstract
  structures of any finite size: orders, transition systems, nets, a small
  machine. Such a theorem says the _design_ is right. It says nothing about
  whether a line of Rust follows the design unless another theorem connects
  them.

A stronger kind of evidence does not retire a weaker one. A proof about a
model and a test on the shipped function fail in different ways, so both stay.

= Reading a claim <reading>

When a document, a comment or a commit says something holds, three questions
settle what it means.

+ *About what?* The Rust function, a translation of it, a model, or a sample
  of inputs.
+ *For which inputs?* All, all within a bound, or those tried.
+ *Resting on what?* A Lean theorem lists the axioms it depends on, and the
  repository pins that list beside the theorem. A test names its generator.

The documents use a small vocabulary for this, defined in
#link("../assurance/evidence.typ")[kinds of evidence]: _machine-checked_,
_finite check_, _by hand_, _cited_, and a few more. A sentence without such a
label is explanation, not a guarantee.

= What is not promised <limits>

- The public interface is not stable.
- Minerva does not authenticate peers, persist state, or decide membership.
  Where an operation needs such a fact it asks you for it by name.
- A theorem about a model is not a theorem about your deployment. The models
  assume what their statements say they assume, for example that a dot is
  minted once.
- Performance figures are measurements of one build on one machine.

Next: #link("check.typ")[checking a claim yourself].
