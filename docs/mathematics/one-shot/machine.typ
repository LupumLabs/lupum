#import "../../lib/document.typ": guide, source, note, status
#show: guide.with("Entries, owners and labels", "The machine: configurations, instructions, and two kinds of authority")

= The heap <heap>

The machine's state is a _heap_: a list of _entries_. An entry's position in
the list is its _label_, a natural number. Entries are only ever added at the
end and never removed, so labels are handed out in order: 0, 1, 2, and a
label, once given, always names the same entry.

An entry is a suspended piece of work that can be run at most once. It has:

- two _bodies_, pieces of code, one for each of two _ports_ called `force`
  and `discard`;
- a _guard_ for each port, fixed when the entry is made, saying whether that
  port may be used at all;
- a _live_ bit, set when the entry is made and cleared the moment one of its
  bodies starts;
- an _open_ bit, set when the entry is made, which anyone can clear;
- a _generation_, a counter that starts at zero;
- an _environment_: values captured when the entry was made.

= Values and owners <values>

Values are the unit, natural numbers, _owners_, left and right injections,
pairs, and a marker for a register whose value was moved out. An owner is a token for one entry. Code can move an owner, keep it,
return it or capture it, but no instruction makes an owner out of a number.
Making an entry is the only source of its owner.

This gives two ways to refer to an entry, with different powers.

#table(
  columns: (auto, 1fr, 1fr),
  inset: 6pt,
  stroke: 0.4pt + rgb("b8c4cf"),
  table.header([], [*By label (a number)*], [*By owner*]),
  [Who can do it], [Any code: a literal names any label.], [Only code that was given the owner.],
  [What it allows], [Clear its open bit; a missing label makes the step go
    `wrong`. Name it in a fault.],
  [Run a body. Read or advance the generation.],
)

One passage leads from owner to label and none leads back: when a body runs,
it is told its own entry's label as a number.

= Code <code>

Code reads its inputs from a stack of _registers_, counted from the top. The
instructions fall into four groups.

/ Plumbing.: Return a register. Produce a literal number. Run one piece of
  code and bind its result for the next. Wrap a value as a left injection.
  Take apart an injection or a pair.
  Emit a public _event_, a number that an observer will see.

/ Allocation.: `make` appends an entry with two given bodies and guards,
  capturing chosen registers, and returns the owner of the new label.

/ Use.: `req` asks to run one port of the entry whose owner is in a
  register. If the entry is live and the port's guard allows it, the live
  bit is cleared and the body runs, starting with its own label and the
  captured environment in its registers; its result is the result of the
  request. Otherwise the request is _rejected_: the result is an ordinary
  value that carries a reason and gives the owner back. `gen` reads the
  generation; `rekey` advances it. Both need the owner.
  `close` takes a number and clears the open bit of the entry with that
  label.

/ Stopping.: `refuse` and `fault` end the whole computation. So does any
  ill-formed step, such as closing a label that does not exist; that outcome
  is called `wrong`. `loop` runs forever.

= Absorbing outcomes <absorbing>

`refuse`, `fault` and `wrong` are _absorbing_: once one occurs, no further
code runs. The pending work is dropped frame by frame and the machine halts
with that outcome. In particular the client that called into a body gets no
turn after the body refuses or faults.

A fault can carry a report about open labels. How much it reports is a
parameter of the machine, the _policy_:

/ `returns`: the fault reports nothing;
/ `strands`: it reports which of the labels named in given registers are
  open;
/ `strandsAll`: it reports every open label.

So the open bit is information that flows only through faults, and under the
first policy not at all.

= Registers that share, registers that move <registers>

A second parameter says what happens when code takes a value that contains
an owner out of a register. Either the value is _copied_, so the register
still has it, or it is _moved_, and the register is left empty. With moving
registers, an accepted request uses the owner up. Reading a generation,
advancing it, closing and faulting look at a register without taking from
it.

With the reference form of forwarding, the three policies and two register
disciplines give six variants. Every
theorem here is stated for a variant and says which variants it covers.

= Forwarding <forwarding>

One more instruction wraps an owner in a private _forwarding cell_ and
returns an owner of the cell; a request through the cell is passed on to the
entry. An earlier theorem about this machine shows that, in its reference
form, forwarding cannot be observed: replacing every forwarding by the plain
owner changes no run's visible behaviour.
#source("proofs/Minerva/Minerva/Affect/OnceEta.lean", [`eta_obs`]). The
theory in these chapters uses that to set forwarding aside: it treats
programs without it and transfers the results to all programs.

The machine has five other forms of the forwarding cell, kept as controls.
For four of them a pinned client sees the forwarding; the fifth is pinned
only where it agrees. The theorems here are for the reference form.

= One step <step>

The machine is deterministic. A _configuration_ is a heap, the forwarding
cells, the registers, a _control_ saying what happens next, and a stack of
pending work. One function maps a configuration to the next one, together
with the event emitted if any, or reports that the machine has halted. It
halts exactly when the stack is empty and the control is a finished value or
an absorbing outcome.

Next: #link("equivalence.typ")[what a client can see].
