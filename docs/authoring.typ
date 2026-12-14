#import "lib/document.typ": guide, source, note, status
#show: guide.with("Writing these documents", "Layout, conventions and the check that keeps links and listings honest")

= Layout <layout>

The documents are Typst sources under `docs/` and in the Minerva package. Each area is a directory:

```
docs/
  index.typ                 the reader's guide
  authoring.typ             this file
  documents.json            the registry of entrypoints
  lib/document.typ          the shared template
  journey/                  from arrival to checking a claim
  assurance/                what a claim means and how it is produced
  mathematics/              the subjects of the proofs
    one-shot/               one subject in depth
```

An area's `index.typ` says what the area answers and in which order to read
it. A chapter is one file with one question. When a subject outgrows a
chapter it becomes a directory with its own `index.typ`, and the parent index
links to that.

= Adding a chapter <adding>

+ Create the file in its area. Import the template by a path relative to the
  file and apply `guide.with(title, subtitle)`:

  ```typ
  #import "../lib/document.typ": guide, source, note, status
  #show: guide.with("Title", "One line on scope")
  ```
+ Register it in #source("docs/documents.json", [the registry]) with an id made
  of the path: `journey/trust.typ` is `journey-trust`. An `index.typ` takes
  the id of its directory: `journey/index.typ` is `journey`.
+ Link it from its area's index, by a path relative to the index.
+ Run `scripts/docs check`.

= Conventions <conventions>

- *One reader in mind.* Write for someone who uses the workspace's crates or
  wants to know what they guarantee. What only a maintainer needs belongs
  beside the code.
- *Explain, do not enumerate.* A list a tool can print does not belong here.
- *Say what stands behind a sentence.* A guarantee names its evidence: a
  theorem, a test, a type. Use `source(path, label)` to point at it. The
  labels of #link("assurance/evidence.typ")[kinds of evidence] are the
  vocabulary.
- *Listings are excerpts.* Rust in a chapter is copied from a file that is
  compiled and run; the first-document chapter is checked for this by a test.
  Lean statements are copied from the proof files by hand.
- *Plain words.* Short sentences. No decoration.
- *Links stay inside what ships.* A chapter links to files of the repository
  and to other registered chapters. It may not depend on local working notes.

= Checking <checking>

`scripts/docs check` builds every registered document with the Typst release
pinned in #source("docs/typst-toolchain.json", [the toolchain pin]), rejects
compiler warnings, and verifies that every local link points at an existing
file in the checkout, outside the local working directories. `scripts/docs build` writes PDFs to the ignored `target/docs/`;
`scripts/docs watch <id>` rebuilds one document as it changes. Links between
registered documents become links between their PDFs. The check does not judge
whether the prose is true; that is the author's and the reviewer's work.

#source("minerva/tests/day_one.rs", [The first-document test]) reads
#link("../minerva/docs/journey/first-document.typ")[the first-document chapter] and fails if a
listing in it is not a verbatim run of the test's own code.
