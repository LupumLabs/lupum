#import "../../lib/document.typ": guide, source, note, status
#show: guide.with("What a client can see", "The observation, the definition of interchangeable, and six examples")

= The observation <observation>

A _program_ is a piece of code. A _client_ of a program is more code that
receives the program's result and carries on: the pair is run as "the program,
then the client with the result in its first register", starting from an
empty heap.

What can be observed of such a run is deliberately little:

- whether it halts;
- if it does, the final control: a value or an absorbing outcome;
- the sequence of events emitted along the way.

The heap at the end is not observed. Neither is the number of steps. A run
that does not halt is observed as nothing at all, whatever it emitted before
going quiet.

= Interchangeable <equivalence>

Two programs are _contextually equivalent_ when no client can tell them
apart: for every client and every possible observation, one program with
that client produces the observation exactly when the other does.

$ e_1 tilde.equiv e_2 quad "iff" quad
  forall K, o. quad "Halts"(e_1 "then" K, o) <==> "Halts"(e_2 "then" K, o) $

In the proof tree this is `CtxEquiv`, over the halting predicate `Halts`
(#source("proofs/Minerva/Minerva/Affect/OnceRun.lean", [`OnceRun.lean`])).
"For every client" is a strong demand: clients may allocate, close labels
they were never given, fault on purpose to read the open bits, and run
forever.

= Why no step bound <fuel>

It is tempting to observe "the state after $n$ steps". That is wrong for this
machine. Two programs that do the same thing in a different number of steps
are separated by a client that pads the run until the bound falls between
them; a finite check found such a pair. The observation must say _some_ number of steps suffices, and
each side may need its own. The halting predicate is stated through the
machine's bounded runner as "there is a bound at which the run has stopped
with this observation", and a separate theorem identifies that with the
existence of a finite run to a halted configuration.

= Six examples <examples>

Each is a pair of programs and the fact about them. The first five are
pinned in the proof tree as theorems about specific programs and clients
(#source("proofs/Minerva/Minerva/Affect/OnceEtaExamples.lean", [`OnceEtaExamples.lean`]));
they are checked by evaluation on the clients they name, within a fixed
number of steps.

== A hidden allocation shows <ex-count>

Program A makes an entry whose body returns 0, and runs it. Program B does
the same with a body that first makes another entry and drops it. Both answer
with 0. But after B the heap is one longer. A client that then closes
"label 1" succeeds against B and goes `wrong` against A.
`allocation_count_separates`.

A program cannot allocate privately. Every allocation moves the count, and
the count is public.

== The same count from different sides <ex-agree>

If the extra entry is made by the program after the body returns, instead of
inside the body, the two agree on every client the pin tries. What matters
is the count at the moments the client has control, not when it moved. `allocation_count_agrees`.

== An absorbing outcome hides everything after it <ex-absorb>

Program A's body refuses. Program B's body allocates, then refuses. On every
client the pin tries they agree, although the heaps differ in length. After
a refusal no client code runs, so nobody is left to count. The main theorem
makes this exact: an absorbing answer carries no view. `absorbing_hides_count`.

This is why the final heap cannot be part of the observation, and why a
correct account of what clients see must record the count only at points
where the client gets control back.

== Closing a label, seen and unseen <ex-open>

Program A's body returns 0. Program B's body closes label 0 first. Under the
policy where a fault reports nothing, they agree on every client the pin
tries: nothing reads the open bit. Under a policy where a fault reports open
labels, a client that faults on purpose reads the difference.
`open_set_dead_under_returns`.

== Owners show their labels <ex-owner>

Each program is an entry whose body makes two inner entries and returns the
owner of the first, or of the second. A client that runs the entry ends with
a different final value. The final control shows which entry an owner is
for.
`owner_label_observed`.

== Events before silence are not seen <ex-diverge>

A body that emits an event and then loops forever, and a body that just
loops, are interchangeable. Neither run halts, so neither has an observation.
This is a consequence of the definition, and the main theorem agrees with it:
the tree records divergence as an answer with nothing attached.

= What the examples add up to <sum>

A client sees: the values and events it is handed; the count of entries,
whenever it has control; the open bits, if faults report them; the labels of
the owners it holds. It does not see: what is in entries it holds no owner
of; anything at all after an absorbing outcome; anything at all in a run that
does not end.

Making that list exact, and proving it is complete, is the subject of
#link("view-tree.typ")[the view tree].
