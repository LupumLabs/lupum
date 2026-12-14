#import "../../lib/document.typ": guide, source, note, status
#show: guide.with("The view tree", "A game the machine plays against itself, and the theorem that it is exactly what clients see")

= The idea <idea>

Quantifying over every client is hard to work with. The view tree replaces
"every client" by a fixed list of questions. A program's tree records the
answer to every finite sequence of those questions. The theorem says the
questions are the right ones: two programs answer all of them alike exactly
when no client can tell them apart.

The questions are not a separate semantics. Each one is a tiny configuration
that the machine itself runs, on the heap as it stands, with no client
around. So the tree is defined by the machine, and cannot disagree with it.

= The game <game>

A _state_ of the game is a heap together with two lists of labels: those the
questioner allocated, and those whose owners the questioner has been given.
The second list is the _held_ labels.

There are five _moves_.

#table(
  columns: (auto, 1fr),
  inset: 6pt,
  stroke: 0.4pt + rgb("b8c4cf"),
  table.header([*Move*], [*What it does*]),
  [allocate], [Append a blank entry. The count goes up by one.],
  [close $k$], [Clear the open bit of label $k$. Any $k$; no owner needed.],
  [request $p$, $k$], [Ask port $p$ of held entry $k$ to run.],
  [generation $k$], [Read the generation of held entry $k$.],
  [advance $k$], [Advance the generation of held entry $k$.],
)

The last three need $k$ to be held. That is the unforgeable authority. The
first two need nothing. That is the forgeable part.

Each move is run by the machine until it halts or forever. Its _answer_ is
one of three things.

/ A return.: The events emitted, the value returned, and the _view_ after:
  the length of the heap, and the list of open labels unless the policy is
  the one under which faults report nothing. Owners in the returned value
  become held. The owner of a blank just allocated does not: it goes on the
  questioner's own list.

/ An absorbing outcome.: The events emitted and the outcome. No view. The
  game is over.

/ Divergence.: Nothing. The game is over.

The asymmetry between the three answers is the content of the examples in
#link("equivalence.typ")[the previous chapter]: the count is visible when
control comes back, hidden after an absorbing outcome, and events before a
divergence are never seen.

= The tree <tree>

The game is deterministic: a state and a move determine the answer and the
next state. The _view tree_ of a program is

- its first answer: the outcome of running the program itself on the empty
  heap;
- and, if that was a return, every finite sequence of legal moves from the
  resulting state, each with its answer.

In the proof tree, `viewTree V e` is this set of traces for program `e` under
variant `V` (#source("proofs/Minerva/Minerva/Affect/OnceView.lean", [`OnceView.lean`])).

= The theorem <theorem>

Stated for every pair of programs:

```lean
theorem view_full_abstraction_all {V : Variant} (hV : V.mode = .reference)
    (hS : V.share = true) (e₁ e₂ : Code) :
    CtxEquiv V e₁ e₂ ↔ viewTree V e₁.erase = viewTree V e₂.erase
```

Read it piece by piece.

- `V.mode = .reference`: the reference form of forwarding. Any of the three
  fault policies.
- `V.share = true`: registers that share.
- `e₁ e₂ : Code`: any two programs. No condition on them.
- `CtxEquiv V e₁ e₂`: no client tells them apart.
- `e.erase`: the program with every forwarding removed, which changes
  nothing a client can see.
- The conclusion: interchangeable if and only if the trees are equal.

The direction from equal trees to interchangeable is _soundness_: the tree
does not miss anything a client could see. It holds for registers that move
as well:

```lean
theorem view_sound_all {V : Variant} (hV : V.mode = .reference) {e₁ e₂ : Code}
    (h : viewTree V e₁.erase = viewTree V e₂.erase) : CtxEquiv V e₁ e₂
```

The other direction is _completeness_: the tree does not record anything a
client could not see. It is proved for registers that share.
#link("frontier.typ")[What is open] explains why moving registers are harder.

#status("Machine-checked, landed", [Both theorems, depending on the three
standard axioms of Lean's logic.
#source("proofs/Minerva/Minerva/Affect/OnceViewSound.lean", [Soundness]) and
#source("proofs/Minerva/Minerva/Affect/OnceViewProbe.lean", [completeness and the equivalence]).])

= What the tree leaves out <omits>

A characterisation is as informative in what it omits as in what it keeps.
The tree has no entry for:

- the contents of entries nobody holds an owner of, beyond their open bits
  and their number;
- the heap after an absorbing outcome;
- the events of a run that does not end;
- the open bits, when faults report nothing;
- how many steps anything took.

By soundness, each omission is a guarantee: a program may differ from
another in any of these ways and remain interchangeable with it.

= What the tree must keep <keeps>

By completeness, with registers that share, a client can see everything the
tree keeps, so none of it could be dropped. Three things that are easy to
leave out:

- the _count_ at every return, since a client can close labels by number;
- the _open labels_ at every return under reporting policies;
- the _generation_ of held entries: two programs that return a fresh owner,
  one after advancing its generation, answer every allocate, close and
  request alike and differ only when the generation is read.

Next: #link("proof.typ")[why the theorem holds].
