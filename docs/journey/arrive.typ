#import "../lib/document.typ": guide, source, note, status
#show: guide.with("What Minerva is, and what it leaves to you", "The problem, the boundary, and the parts")

= The problem <problem>

Several machines each hold a copy of some state and change it without asking
one another first. Messages between them are delayed, duplicated, reordered or
lost. Later the copies must agree, and each must be able to say which changes
it has seen. Wall clocks do not settle the order of events on different
machines. What can be settled is _causal_ order: which change could have known
of which.

Minerva is the bookkeeping for that. It gives every event an identity, records
what each replica has seen, delivers changes in an order that respects
causality, and merges states so that replicas which have seen the same changes
read the same result.

= Mechanism, not policy <boundary>

Minerva draws one line and keeps to it. On its side: it validates structure,
preserves causal invariants, refuses what it cannot accept with a typed
refusal, and states its resource bounds. On your side: whom to trust, when to
retry, how to resolve a conflict in meaning, when to reclaim storage, and who
is a member.

The line shows in the interface. An operation that depends on a fact Minerva
cannot verify takes that fact as a value whose constructor names the trust
being extended. You will meet `Vouched::trust` and `Retired::trust` in
#link("../../minerva/docs/journey/first-document.typ")[the first document]. The name is there so that a
reviewer can find every place where your system makes such a decision.

The sequence store keeps identities and order, not what an element means.
The text of a character, the body of a row, the payload of a message stay
yours, keyed by the identity Minerva minted.

= The parts <parts>

The library has four public modules.

/ `kairos`: Hybrid logical clocks. A stamp is 128 bits: physical time, logical
  time, a tag you define, and the identity of the station that issued it.
  There is a thread-safe clock and a single-threaded one.

/ `metis`: Causality: delivery in causal order, exact sets of event
  identities, tracking of what is stable, replicated stores, sequences that
  several authors edit at once, membership that is recorded rather than
  assumed, and more besides.

/ `presentation`: Finite presentations of transition models, admitted within
  budgets.

/ `chronos`: Time sources backed by the operating system, behind the optional
  `std` feature.

With default features off, the core needs only `alloc`, so it runs on bare
targets. It is written in safe Rust only; the crate forbids `unsafe`.

Beside the library there are companion crates with their own manifests. Most
are experimental and can be left for later: a bounded checker for
intuitionistic logic over finite models, a small proof language with its core
and executor, finite geometry of simplices and cubes with an execution
boundary for effects that may be used at most once, and a kernel for the
combinatorics of cubes. #source("issy/README.md", [The Issy README]) names
the main ones, and each has its own README in its directory. One companion, `potentia`,
is a dependency of the library itself.

= Where it stands <status>

#status("Status", [The public interface is not stable. The README's status
section and the changelog say what changed between releases and how to
migrate.])

The mathematics behind the library is larger than the library. Some of it
proves properties of the shipped code; some of it is foundations the design
rests on; some is research that the design may or may not use.
#link("trust.typ")[What you may rely on] says how to tell which is which.

Next: #link("../../minerva/docs/journey/first-document.typ")[a first replicated document].
