#import "../lib/document.typ": guide, source, note, status
#show: guide.with("Kinds of evidence", "A small vocabulary, and what each word quantifies over")

Every claim in these documents that is meant as a guarantee carries one of the
labels below. Boxes headed otherwise, such as a note on status, are not
guarantees. The label says what kind of thing supports the claim. It is not
a grade of confidence; two labels are not comparable when they speak about
different objects.

= The labels <labels>

#table(
  columns: (auto, 1fr, 1fr),
  inset: 6pt,
  stroke: 0.4pt + rgb("b8c4cf"),
  table.header([*Label*], [*What supports the claim*], [*What it speaks about*]),
  [Machine-checked],
  [A theorem accepted by the Lean kernel, with its axioms pinned.],
  [Every instance the statement quantifies over. Nothing else.],
  [Finite check],
  [An exhaustive computation over a stated finite domain.],
  [That domain. The claim names it and its size.],
  [Tested],
  [A run of the real code or tool, with the command recorded.],
  [That run, on that version.],
  [By hand],
  [A written argument that one person has checked.],
  [What the argument covers, on that person's reading.],
  [Read],
  [The source was opened and says so.],
  [The code at that revision.],
  [Cited],
  [A published source, opened, with the place in it.],
  [What the source proves, under its hypotheses.],
  [Reported],
  [A second-hand account of a source that was not opened.],
  [Only that someone says so.],
  [Recalled],
  [A title or result from memory.],
  [A lead to follow, not a fact.],
  [Not found in print],
  [A search that says where it looked and when.],
  [The places searched. Not a claim that nobody has done it.],
  [Open],
  [Nothing yet.],
  [A question.],
)

Machine-checked claims come in two states. _Landed_ means the theorem is
committed on the development branch and the repository's checks passed at
that commit. _Staged_ means it compiles in a working copy and has not yet
been through the review described in
#link("landing.typ")[what stands behind a landed result].

= Why a finite check is not a small proof <finite>

A finite check answers a question about a domain completely. It says nothing
beyond the domain, and that matters. A
property can hold on every instance of one size and fail at the next. A
partition can look independent of a parameter only because no instance in
the domain exercises the parameter; that happened here, and
#link("../mathematics/one-shot/frontier.typ")[the list of open questions]
records it. So a finite check
is reported with its domain, and a claim that rests on one says "on this
domain", not "in general".

Finite checks earn their keep in two places. Before a proof, they test the
statement: a false statement is cheaper to find by enumeration than by a
failed proof. After a proof, they are an independent reading of the same
claim by a different mechanism.

= Why the object matters more than the label <object>

"Proved" is not one thing. A theorem may be about a Rust function's
translation, about an abstract model, or about a function restricted to a
bound. These do not rank; they differ.

- Bounded model checking covers the real function, for inputs up to a size.
- A deductive proof of the source covers the real function, for all inputs,
  for the few functions that have one.
- A theorem about translated code covers a model of the function, for all
  inputs.
- A theorem about an abstract structure covers the design, at any finite
  size, and no code at all.

A claim that moves from one object to another without saying so is the most
common way for a true theorem to become a false sentence. The remedy is
habit: name the object in the sentence.

= Negative results <negative>

"Not found" is evidence too, when it says where the search looked. A claim
that something is absent from the literature is written as _not found in
print_, with the scope of the search, never as _new_. A check that fails is
recorded with the form that failed, because a different form may succeed.
