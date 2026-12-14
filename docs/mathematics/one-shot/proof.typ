#import "../../lib/document.typ": guide, source, note, status
#show: guide.with("Why the theorem holds", "The argument in outline: locality of a step, a relation at the boundary, and a client built from a difference")

This chapter gives the shape of the proof, enough to see why each part is
needed. The modules have the details; their names are given as the argument
reaches them.

= Soundness: equal trees, no client can tell <soundness>

Fix two programs with equal trees and one client. Run both pairs. The plan is
to follow one run and build the other beside it, keeping the two in step at
every moment when the _client_ has control.

== What "in step" means <relation>

At such a moment the two machines have the same registers, the same control,
the same stack and the same forwarding cells: everything that belongs to the
client. Their heaps have the same length and agree on the entries the client
made. They may differ arbitrarily in the entries the programs made, the
_value entries_, with one constraint: if each heap is turned into a game
state by replacing the client's entries with blanks, the two game states have
the same traces from here on.

Two bookkeeping facts ride along. The client's part of each machine holds
owners only of its own entries and of held value entries. And the value
entries hold no owner of a client entry.

== A step of the client <client-step>

Suppose the client takes a step that is not a request of a value entry.
Three facts about a single step of the machine show that both sides take the
_same_ step and stay in step.

/ A step reads an entry only through its owner.: Replace any entries that the
  step holds no owner of, keeping their open bits, and the step does the same
  thing to everything else. (`step_patch`,
  #source("proofs/Minerva/Minerva/Affect/OncePatch.lean", [`OncePatch.lean`]).)
  Since the client holds no owner of an unheld value entry, the two sides'
  different value entries do not affect its step.

/ Owners are not forged.: If the client's part holds owners only of permitted
  entries before a step, it does so after. The only new owners a step creates
  are of the entry it just made and of a new forwarding cell. An accepted
  request also hands the body the owners its entry captured, so that entry
  must be one whose captures are accounted for. (`clean_step`,
  #source("proofs/Minerva/Minerva/Affect/OnceClean.lean", [`OnceClean.lean`]).)

/ What a step does to the heap is one of four things.: Nothing; append an
  entry; clear one open bit; change one entry it holds the owner of.
  (`step_act`.) The second and third are moves of the game, played on both
  sides with the same answer because the trees are equal.

When the client reads or advances the generation of a _held_ value entry,
the two sides' entries differ, but the game has a move for exactly that, and
equal trees answer it alike.

Under the policy where faults report nothing, the two heaps may also differ
in open bits. An earlier lemma shows a step never reads them under that
policy, so the comparison is made with all bits set.

== A request of a value entry <request>

Now the client asks a held value entry to run. The two sides run _different_
code, possibly for different numbers of steps. Here the game does the work.

The body starts with its own label and its captured environment, and with no
owner of any client entry. Three more facts say its run inside the client's
machine is the same as its run in the game, alone:

- it never touches a client entry beyond open bits, by the first fact above;
- it reads no forwarding cell and makes none (`step_withPriv`,
  `fwdFree_step`);
- it never looks at the stack below where it started (`step_under`,
  #source("proofs/Minerva/Minerva/Affect/OnceRun.lean", [`OnceRun.lean`])).

So the request, in the real machine, _is_ one move of the game
(`req_seg`,
#source("proofs/Minerva/Minerva/Affect/OnceViewSeg.lean", [`OnceViewSeg.lean`])).
The trees are equal, so both sides get the same answer:

- _a return_: both come back to the client with the same value and events,
  and the new game states still have equal traces. In step again.
- _an absorbing outcome_: both runs end here. No client code follows, the
  stack drains silently (`drain`), and the observations are equal. The heaps
  may differ in any way; nobody is left to look.
- _divergence_: neither run halts, so neither has an observation.

== Putting it together <induction>

Induction on the length of the first side's halting run. Each client step and
each returned request shortens what is left; the two terminal cases end it.
(`sound_run`,
#source("proofs/Minerva/Minerva/Affect/OnceViewSound.lean", [`OnceViewSound.lean`]).)
The program's own first run is handled like a request.

Nothing in this argument looks at what the client's code _is_. It uses only
what any code can and cannot do in one step.

= Completeness: different trees, some client can tell <completeness>

Conversely, suppose the trees differ. Because the game is deterministic,
there is a _first difference_: a sequence of moves that both sides answer
alike, followed by one move they answer differently.

Build a client from it. It plays the common moves, one after another,
keeping every value it is handed. Each returned value is taken apart until
every owner in it sits in a register of its own, so that later moves can use
it. It allocates only the blanks the sequence calls for, since any other
allocation would change the count. Then it plays the last move and applies
one of three tests.

- If the answers differ in events, value or outcome, it stops: the
  observation already differs.
- If they differ only in the count, it closes the smaller count as a label.
  One side goes `wrong`.
- If they differ only in the open labels, it faults naming a label in the
  difference. The reports differ.

That this client behaves as intended on each side is proved by following it
move by move, with the same "a request is one move of the game" lemma as
before. (`probe`, `view_complete`,
#source("proofs/Minerva/Minerva/Affect/OnceViewProbe.lean", [`OnceViewProbe.lean`]).)

The client must still hold an owner when the sequence asks it to use one.
With registers that share, an owner once given is kept. With registers that
move, an accepted request uses the owner up, and this step of the argument
needs more. That is the open case.

= Forwarding <forwarding>

Both halves are proved for programs without forwarding. A separate argument
reads the earlier invisibility theorem through the halting observation: a
pair of program and client and the same pair with all forwarding removed
have the same observations. So two programs are interchangeable exactly when
their forwarding-free forms are, and the theorems extend to all programs.
(`ctxEquiv_erase`,
#source("proofs/Minerva/Minerva/Affect/OnceErase.lean", [`OnceErase.lean`]).)

= How the proof was produced <method>

The statements were fixed and tested before any of this was proved.
#link("../../assurance/statements-first.typ")[Statements first] tells that
story, with this theorem as its example.

Next: #link("frontier.typ")[what is open].
