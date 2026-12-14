#import "../../lib/document.typ": guide, source, note, status
#show: guide.with("What is open", "Where the theorem stops, what is known beyond it, and what would settle each question")

A result is easier to trust when its edge is drawn. This chapter lists what
the theorem does not cover, with the evidence there is on the far side and a
label on each piece of it. The labels are those of
#link("../../assurance/evidence.typ")[kinds of evidence].

#note[
  The finite checks and literature searches reported here ran in working
  files outside the repository. They are leads, not repeatable tests. Every
  finite check below compares trees cut at depth 3.
]

= Registers that move <moving>

#status("Open", [Completeness when using an owner moves it. Soundness holds
there.])

With moving registers, an accepted request uses the owner up, so the client
built in the completeness proof cannot play a later move on that label. The
game still allows such moves.

What is known:

- _Finite check._ On 1,659 small programs, and again on 38,160, every pair of
  programs with different trees has a first difference on a sequence that
  never needs a used-up owner, and the tree restricted to such sequences
  separates the programs exactly as the full tree does.
- _By hand._ A move on a used-up label should carry no news. A request of
  it is rejected, because the entry is no longer live. A generation read
  returns the earlier value plus the client's own advances. So such moves
  could be deleted from a shortest difference.
- _By hand._ The deletion is safe if programs never hold an owner that the
  client was given. For programs whose entries capture nothing, that follows
  from the lemma that owners are not forged. With captures it needs a
  property that is neither stated nor proved: without sharing, each owner is
  in one place at a time.

What would settle it: completeness for moving registers, by that route, or a
pair of programs that only a copying client can separate.

= The variants are not a chain <variants>

Each of the six variants has its own notion of interchangeable. They are
related, but not simply.

- _By hand._ The two policies under which a fault reports open labels both
  refine the policy under which it reports nothing: programs
  interchangeable under a reporting policy are interchangeable under the
  silent one. The policy enters the machine only in what a fault carries.
- _Finite check, 1,659 programs._ The trees of the two reporting policies
  are incomparable. Reporting all open labels reveals an allocation made
  just before a fault. Reporting only the named labels distinguishes a fault
  that names an open label from one that names none. Each separates programs
  the other identifies.
- _Finite check, 38,160 programs._ Sharing and moving registers give
  incomparable partitions by tree. Only this larger domain has programs
  whose tree depends on the discipline: 89 of them. Whether the two notions
  of interchangeable are incomparable does not follow, since completeness is
  open for moving registers.

No theorem relates the six. One tree with a projection for each variant
would be a cleaner statement than six trees, if it is true.

= Clients that cannot read owners <blind>

The observation shows the final value, owners and their labels included. If
it hid owners, more programs would be interchangeable: two that differ only
in _which_ fresh entry they return would no longer be told apart by running
it and returning the owner. The expected answer is that held entries may
then be matched up to a renaming while numbers stay fixed.

- _Finite check._ On one pair of programs and 993 clients under each variant,
  a relation of that kind holds at the points where the client has control
  and fails if it is required at every step: a body is told its own label as
  a number when it starts.
- _Cited._ Birkedal, Jaber, Sieczkowski and Thamsborg (Information and
  Computation 249, 2016, Theorem 13 and Figure 5) relate integers by identity
  and references by a partial bijection, and prove soundness, for a language
  whose integers name nothing. That covers the owner half of the question.

#status("Open", [No statement of this in Lean.])

= Callbacks <callbacks>

A body takes no argument and cannot call back into its client. If it could,
client code would run in the middle of a body, and the lemma that makes a
request one move of the game would fail as stated: the game would need moves
in both directions, each side seeing the other's allocations.

- _Not found in print._ One outside search (November 2026) found no sound and
  complete account for a language with callbacks and an observable
  allocation count.

#status("Open", [Research. Nothing here depends on it yet.])

= A real store <store>

The machine is a model. The entry store of the companion crate Affectio
differs from it in ways that matter to a theorem: closing takes a handle, not
a number; handles can be copied and carry a generation; a client reads keys
through the public interface. And the store's translation into Lean makes
handles forgeable, which the Rust interface does not.

#status("Open", [No theorem of this kind about that store or its
translation. #link("../../assurance/translation.typ")[From Rust to Lean]
says what form it would have to take.])

= Questions about the tree as an object <object>

Three questions that the theorem makes it possible to ask.

/ Which trees are trees of programs?: The theorem says when two programs
  have the same tree. It does not say which sets of traces arise. A body
  runs at most once (by hand). On 1,659 programs the count enters a
  program's answers only through thresholds and a shift (finite check).

/ Is interchangeability decidable?: The game is deterministic and a program
  is finite, but the count is unbounded. A bound on the length of a shortest
  difference would give a decision procedure. No such bound is known here.

/ Are there equations?: On a finite check, some hold under every variant:
  closing a label twice is closing it once; closing an older label commutes
  with an allocation; nothing after a refusal matters. Some fail, and
  instructively: an unused allocation cannot be dropped, and two allocations
  do not commute. Whether finitely many equations generate all the true ones
  is not known.
