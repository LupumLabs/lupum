#import "lib/document.typ": guide, source, note, status
#show: guide.with("Issy: a reader's guide", "Where to start, what each part answers, and how the documents fit together")

Issy is a workspace for mathematics in Lean and its connections to Rust. One
path through it is Minerva, a Rust library for causal ordering in distributed
systems with a body of machine-checked mathematics behind it. These documents
are written for someone who uses the workspace's crates or wants to know what
they guarantee. They are not an API reference and they do not describe the
repository file by file. Minerva's API reference is on
#link("https://docs.rs/minerva")[docs.rs]; the source tree describes itself.

= Three ways in <ways>

/ You want to build something.: Start with
  #link("journey/index.typ")[the journey]. It goes from what Minerva is, through
  a first replicated document, to what you may rely on and how to check it.

/ You want to know what is guaranteed.: Read
  #link("assurance/index.typ")[how Issy earns a claim]. It says what each kind
  of evidence quantifies over, how a theorem is stated before it is proved, and
  what stands behind a result once it is in the repository.

/ You want the mathematics.: Read
  #link("mathematics/index.typ")[the mathematics]. It maps the subjects and goes
  into one of them in depth: a small machine with one-shot entries, and the
  theorem that says exactly what a client can observe of a program.

= The map <map>

#table(
  columns: (auto, 1fr),
  inset: 6pt,
  stroke: 0.4pt + rgb("b8c4cf"),
  table.header([*Area*], [*What it answers*]),
  [#link("journey/index.typ")[Journey]],
  [What is this, how do I use it, what can I trust, how do I check.],
  [#link("assurance/index.typ")[Assurance]],
  [What a claim means here, how it is produced, and how it is kept honest.],
  [#link("mathematics/index.typ")[Mathematics]],
  [What the proofs are about, subject by subject, with one subject in depth.],
  [#link("authoring.typ")[Writing these documents]],
  [How the tree is laid out and how to add to it.],
)

= How the tree grows <growth>

Each area is a directory with an `index.typ` that introduces it and links its
chapters. A chapter is one file that answers one question and can be read on its
own. A subject that needs several chapters gets a directory of its own inside
its area, again with an `index.typ`. Nothing here repeats what a tool can
print: no lists of functions, no inventories of files. A chapter earns its
place by explaining why something is the way it is, or by taking a reader from
one state of understanding to the next.

#note[
  The first chapters cover the parts their author knew at first hand: the
  journey of a new user, the practice of proof, and the one-shot machine.
  Petri nets, process calculi and the intuitionistic checker have a paragraph
  each in the map of the mathematics and no chapter yet. Clocks, causal
  delivery, sequence stores and membership have none yet.
]

= Elsewhere in the repository <elsewhere>

- #source("minerva/README.md", [The Minerva README]): installation and features;
  #source("minerva/ASSURANCE.md", [its assurance notes]): the checks a release must pass.
- #source("docs/target_arch/index.adoc", [The target architecture]): where the
  design is meant to go, and what it will not do.
- #source("docs/bib/index.adoc", [The bibliography]): the sources the work
  rests on.
- #source("proofs/README.md", [The proof tree's own guide]): subject by
  subject, with the import rules, for someone changing the proofs.
