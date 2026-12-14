#import "../lib/document.typ": guide, source, note, status
#show: guide.with("The mathematics", "What the proofs are about, subject by subject")

The proof tree is organised by subject, not by the code it serves. A subject
owns its definitions and may depend on other subjects only in stated ways.
This chapter says in a paragraph what each subject is about. One subject has
chapters of its own so far; the others point to the guide kept beside their
proofs, where one exists.

= In depth <depth>

/ #link("one-shot/index.typ")[The one-shot machine.]: A small deterministic
  machine in which allocation hands out consecutive numbers that any program
  can name, while running an entry or reading its generation needs an owner
  that cannot be forged. The main theorem characterises what a client can
  observe of a program by a tree of questions and answers. With registers
  that share, two programs are interchangeable exactly when the trees of
  their forwarding-free forms are equal. With registers that move, equal
  trees suffice and the converse is open.

= The subjects <subjects>

/ Order.: Partial orders and the finite structures built on them: sets with
  finite support, recognising a poset from data with certificates, and
  coefficients carried along typed paths.
  #source("proofs/Minerva/Minerva/Order/README.md", [Its guide.])

/ Transition.: Labelled transition systems as data: recorded runs, matching
  one system's steps against another's, calibrating what an observation can
  distinguish, and testing by words.
  #source("proofs/Minerva/Minerva/Transition/README.md", [Its guide.])

/ Process.: Process calculi and their laws: a finite synchronous calculus
  with scoped name passing, atomic rendezvous, and programs over locks with
  their deadlocks and classes of runs.
  #source("proofs/Minerva/Minerva/Process/README.md", [Its guide.])

/ Petri.: Composition of weighted token nets and what composition conserves.
  The central criterion says when several participants can fire together:
  each one's demand must fit its reserved share, and the shares together
  must fit the marking.
  #source("proofs/Minerva/Minerva/Petri/README.md", [Its guide.])

/ Intuit.: Intuitionistic semantics: formulas, forcing in Kripke models,
  typed finite programs, and observers with limited resources.
  #source("proofs/Minerva/Minerva/Intuit/README.md", [Its guide.])

/ Affect.: Computations indexed by evidence and sequencing that depends on
  it, and resources that may be used at most once. The one-shot machine
  lives here.

/ Issy.: Derivations for the implicational fragment of the Issy proof
  language.

/ Integration.: Comparisons between subjects: when two descriptions of the
  same thing agree, and examples where a tempting converse fails.
  #source("proofs/Minerva/Minerva/Integration/README.md", [Its guide.])

/ Verification.: Correspondence with programs: theorems that connect the
  mathematics above to functions translated from Rust.
  #link("../assurance/translation.typ")[From Rust to Lean] says what such a
  theorem means.

/ Experiments.: Research that is checked but whose role is not settled. A
  result is placed here by what it is for, not by whether it is correct or
  original.
  #source("proofs/Minerva/Minerva/Experiments/README.md", [Its guide.])

= How the subjects relate to the code <relation>

Three relations occur, and it matters which one a given theorem stands in.

- _Foundation._ The design assumes the fact. For example, that joins over a
  roster reach the same endpoint whatever the order of local steps is proved
  once, abstractly
  (#source("proofs/MinervaOrder/MinervaOrder/FairClosure.lean", [`FairClosure`])).
- _Correspondence._ A theorem about a translated function. This is the
  relation that speaks about shipped code, under the premises stated in
  #link("../assurance/translation.typ")[From Rust to Lean].
- _Model._ A small system built to answer a question the code raises. The
  one-shot machine is a model: it is not any crate's store, and its theorem
  is about the machine.

A result in Experiments stands in none of these yet.

#source("proofs/README.md", [The proof tree's guide]) describes each subject,
the import rules and the rules for placing new work. Each subject's guide
describes its modules.
