#import "../lib/document.typ": guide, source, note, status
#show: guide.with("Checking a claim yourself", "The commands, and how to read what they print")

Nothing here asks you to take a document's word. This chapter shows how to run
the evidence behind three kinds of claim: a behaviour, a theorem, and a
document.

= A behaviour <behaviour>

The first-document chapter is a test. From a checkout:

```sh
cargo test --test day_one
```

Two tests run. One plays the story of
#link("../../minerva/docs/journey/first-document.typ")[the first document] and asserts each outcome. The
other reads the chapter and fails if a listing in it is not a verbatim run of
the test's own source. If it passes, the code you read is in the file that
ran.

Every `cargo test` in a checkout needs one pinned sibling repository beside
this one; #source("minerva/ASSURANCE.md", [Minerva's assurance notes]) say which and how. Plain
`cargo test` runs the library's suites and the repository's checks on the
proof sources. It does not build the Lean proofs. The run over the whole
workspace also covers the companion crates; some long fixture suites are
opt-in, and the same notes list them.

= A theorem <theorem>

The proofs live under `proofs/`, in Lean 4 with the Mathlib library. To check
one module and everything it depends on:

```sh
cd proofs
lake build Minerva.Affect.OnceViewProbe
```

The first build compiles Mathlib and takes a long time; later builds are
incremental. A successful build means the Lean kernel accepted every proof in
those files.

A build tells you a statement was proved. It does not tell you which
statement, or from what. For that, read two things in the file.

/ The statement.: Find the theorem by name and read it as mathematics. The
  chapter on #link("../mathematics/one-shot/view-tree.typ")[the view tree]
  walks through one. A theorem's name and its comment are not the claim; the
  statement is.

/ The axioms.: At the end of each file is a block of this form for each
  public theorem and definition:

  ```lean
  /-- info: 'Minerva.Affect.OnceEta.view_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms Minerva.Affect.OnceEta.view_sound
  ```

  It makes the build fail if the set of axioms the theorem depends on ever
  changes. The three named there are the standard axioms of Lean's logic. A
  theorem that depended on an unproved assumption would show `sorryAx` in
  that list, and the file would not build with the guard as written.

One more test checks each enrolled family of proof files. It compares the
number of guards in each file with an inventory kept beside the files, and
for most families it also checks that every public theorem has a guard. The
one-shot files are enrolled.

```sh
cargo test --locked --test proof_hygiene
```

= A document <document>

These documents are checked too.

```sh
scripts/docs check
```

It builds each one with a pinned compiler and verifies that every link to a
file in the repository points at a file that exists.
#link("../authoring.typ")[Writing these documents] says what the check covers
and what it does not: it finds a broken link, not a false sentence.

= When something fails <failure>

A failing test or build is information about the checkout in front of you.
Before concluding that a guarantee is broken, check that the tree is clean and
that the toolchain is the one the repository pins: the Rust version named in
the README, the Lean version in `proofs/lean-toolchain`. If it still fails,
the failure is the finding; the statement that failed says what no longer
holds.

Next: #link("../assurance/index.typ")[how Issy earns a claim], or
#link("../mathematics/index.typ")[the mathematics].
