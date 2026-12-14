#import "../lib/document.typ": guide, source, note, status
#show: guide.with("Credit and prior work", "How a statement about the literature is made and labelled")

A proof tree accumulates sentences such as "this follows the method of" and
"this was not found in print". They are claims too, and they are easy to get
wrong: a remembered title, a theorem number copied from a summary, a result
that holds under hypotheses nobody reread. This chapter states the rules the
repository follows for them.

= The rules <rules>

+ *A source is cited only after it was opened.* A module header that credits
  a paper gives the place in it: the theorem, lemma or section. If only a
  summary was read, the label is _reported_. If only the title is remembered,
  the label is _recalled_, and a recalled source is a lead, not a credit.
+ *A result is transferred only with its hypotheses.* "Theorem 4 of that
  paper" is checked against the definitions here before it is used. A printed
  theorem about a language without the feature in question is recorded as
  the nearest result, not as an instance.
+ *Absence is scoped.* When nothing was found, the sentence says _not found in
  print_ and what was searched. It does not say _new_. A scoped negative is a
  complete answer to "is this known?" for the purpose of deciding what to
  build; it is not a claim of priority.
+ *Ours is said plainly.* Where a definition or theorem was made here, the
  header says so, next to what it borrowed.

= How a question is put to the literature <questions>

A question that outside work could answer is written as a prompt with a fixed
shape: the decision it serves, the facts already established here with their
labels, what has been searched before, hypotheses to confirm or refute, and
what answer would change the plan. Once a prompt has been sent it is not
edited; a correction is a new prompt.

What comes back is audited before any of it is used. The audit reruns
whatever checks came with the answer, opens the sources behind the claims a
decision would rest on, and tests any statement about this repository's own
definitions against those definitions. Only then does a result enter a module
header or change a plan. Prompts, answers and audits are working material
kept outside the repository; what reaches the repository is the header.

= An example of the labels in use <example>

The header of the soundness proof for the one-shot machine reads, in part:

#note[
  Method in print: interface preservation at the points where the context has
  control (Patrignani and Clarke, Computer Languages, Systems and Structures 42
  (2015), Lemma 1; cited). The game, its view and this proof are for this
  machine: not found in print; ours.
]

Three statements with three standings. The method is credited to a source
that was opened, with the place. The absence is stated as not found, not as
new. And what was made here is called ours, without a claim about who else
may have made it. The header falls short of rule 3 in one respect: it does
not say where the search looked. That scope is recorded only in working
notes, and a later revision of the header should carry it.

#source("proofs/Minerva/Minerva/Affect/OnceViewSound.lean", [The header
itself]) is the authority; this is a reading of it.
