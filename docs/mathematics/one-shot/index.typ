#import "../../lib/document.typ": guide, source, note, status
#show: guide.with("The one-shot machine", "Names anyone can forge, authority nobody can, and exactly what a client sees")

= The question <question>

A store hands out handles. A client holds some of them and calls the store
through them. Suppose two implementations of a component behind the store
differ inside: one allocates an extra entry, one closes something it did not
need to. When can a client tell?

An answer that assumes a client can only compare names does not apply here.
That assumption fails twice. Entries
are numbered in the order they are allocated, so a client that knows the
numbering can _count_ what a component allocated. And a client can name an
entry by its number without ever having been given it. What the client cannot
do by number is _use_ the entry: that takes an owner, and owners cannot be
made from numbers.

The one-shot machine is a small setting that has both features. Its main
theorem answers the question for that setting.

#status("Machine-checked, landed", [For every two programs of the machine,
with registers that share, being interchangeable under every client is the
same as having equal _view trees_, taken of the programs with forwarding
removed. Equal view trees give interchangeability also when registers move;
the converse is open there.
#source("proofs/Minerva/Minerva/Affect/OnceViewProbe.lean", [`view_full_abstraction_all`]),
#source("proofs/Minerva/Minerva/Affect/OnceViewSound.lean", [`view_sound_all`]).])

= The chapters <chapters>

+ #link("machine.typ")[Entries, owners and labels.] The machine: what a
  configuration is, what each instruction does, and the two kinds of
  authority.
+ #link("equivalence.typ")[What a client can see.] The observation, the
  definition of interchangeable, and six small examples that show where
  intuition goes wrong.
+ #link("view-tree.typ")[The view tree.] The game whose traces form the
  tree, and the theorem, statement by statement.
+ #link("proof.typ")[Why the theorem holds.] The argument in outline: a few
  facts about one step of the machine, a relation that holds whenever the
  client has control, and a client built from the first place two trees
  differ.
+ #link("frontier.typ")[What is open.] Clients whose registers move, clients
  that cannot read owners, callbacks, and the store itself.

= What kind of result this is <kind>

It is a theorem about a model. The machine is not a store of any crate, and
nothing here is a statement about shipped code. What the theorem gives is a
worked answer to "what does a client observe when allocation is visible",
and a proof that never looks inside the client. #link("../../assurance/translation.typ")[From Rust to Lean]
explains why the translated store raises exactly this question.

The machine is defined in
#source("proofs/Minerva/Minerva/Affect/OnceEta.lean", [`OnceEta.lean`]). The
modules beside it whose names begin with `Once` hold the theory.
