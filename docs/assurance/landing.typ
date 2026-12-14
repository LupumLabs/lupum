#import "../lib/document.typ": guide, source, note, status
#show: guide.with("What stands behind a landed result", "Guards, inventories, boundaries, the ledger and the review")

A theorem that compiles on someone's machine is _staged_. It is _landed_ when
it is committed on the development branch and the repository's own checks
would notice if it were removed or quietly made to depend on something new.
This chapter lists those checks, from the smallest to the largest. Each
exists because the failure it prevents is silent.

= The axiom guard <guard>

Lean can print the axioms a theorem depends on. In the enrolled families of
proof files, each public theorem is followed, at the end of its file, by a
block that runs that command and compares the output with the text recorded
when the theorem landed. If a later change makes the theorem depend on
anything else, the file no longer builds.

The failure this prevents: a proof is repaired by assuming something, and
nobody notices. An unfinished proof shows up in that list under the name
`sorryAx`, so a guard that lists only the standard axioms also certifies that
the proof is complete.

A guard pins what a theorem rests on. It does not pin what the theorem says.
A weakened statement is caught by reading it.

= The inventory <inventory>

Guards can be deleted. So each family of proof files keeps a small table
beside it with the number of guards each file must have, and a test compares
the table with the files. For most families the test also checks that every
public theorem has a guard. Removing a theorem, or its guard, fails the test
unless the table is changed too, and a change to the table is visible in
review.

= The import boundary <boundary>

The proofs are organised by subject, and subjects may depend on one another
only in stated ways. Foundations may not import research. Mathematics may not
import code translated from Rust; correspondence with code has its own
subject. A script reads the actual imports of each file and compares them
with what that file is allowed, so a theorem cannot come to rest on something
its subject is not supposed to know about.

The failure this prevents: a statement that reads as mathematics but holds
only because of a detail of one implementation.

= The ledger <ledger>

Some claims connect a theorem to shipped code. Each such claim is an entry in
a ledger: what is claimed, which files it rests on, and a digest of those
files as they were when the claim was last reviewed. A test recomputes the
digests. When a file under a claim changes, the claim is flagged until
someone reviews the change and renews the entry, and the history of reviews
is append-only.

The failure this prevents: code moves on while the sentence about it stays.

= The review <gate>

A change reaches the development branch through a review tool. It runs
formatting, lints and the workspace tests, then an independent review of the
change. Changes it flags as risky also need the owner's approval. The tool
makes the commit. Its rules are not kept in this repository, so this
paragraph describes practice, not something a checkout can verify.

= What a reader can conclude <conclude>

For a result these documents label _machine-checked, landed_:

- the statement in the file is proved, by a proof the Lean kernel checked;
- it depends on the axioms listed beside it and on no others;
- the build would fail if those axioms changed, and the inventory test would
  fail if the theorem's guard were removed.

What a reader cannot conclude from the label alone is that the statement says
what its name suggests. For that, read the statement. The chapters under
#link("../mathematics/index.typ")[the mathematics] walk through the ones that
matter most.

#note[
  The scripts and tests named here are part of the repository, not of the
  published library. #source("minerva/ASSURANCE.md", [Minerva's assurance notes]) say how to run them in
  a checkout, and #link("../journey/check.typ")[checking a claim yourself]
  shows the two most useful ones.
]
