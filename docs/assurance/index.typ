#import "../lib/document.typ": guide, source, note, status
#show: guide.with("How Issy earns a claim", "What a claim means, how it is produced, and how it is kept honest")

A guarantee is worth what its evidence is worth, and evidence is only as good
as the care with which it is reported. This area describes the practice. It is
written for a reader who wants to know how far to trust a sentence that begins
"Issy guarantees", and for anyone who adds such a sentence.

= The idea in one paragraph <idea>

State the claim before trying to prove it. Test the statement where it can be
tested, on every small case, before spending effort on a proof. Prove it in a
proof assistant, whose kernel checks every step. Record beside the theorem
exactly what it depends on, and make the build fail if that changes. Say in
plain words what the theorem is about and what it is not about. Report each
kind of evidence under its own name and never round one up to another.

= The chapters <chapters>

+ #link("evidence.typ")[Kinds of evidence.] The vocabulary: what
  _machine-checked_, _finite check_, _by hand_ and _cited_ mean, and what each
  quantifies over.
+ #link("statements-first.typ")[Statements first.] How a theorem is produced:
  frozen statements, tests of the statements, the proof assembled from parts,
  and one worked example from start to finish.
+ #link("landing.typ")[What stands behind a landed result.] Axiom guards,
  inventories, import boundaries, the ledger and the review gate.
+ #link("translation.typ")[From Rust to Lean.] What a theorem about translated
  code says about the code, and why some statements must restrict the clients
  they quantify over.
+ #link("attribution.typ")[Credit and prior work.] How a statement about what
  is or is not in the literature is made and labelled.

= What this practice does not give <limits>

It does not make the statements the right ones. A machine checks that a proof
proves its statement; whether the statement captures what a user needs is a
judgment, and the documents try to expose it by walking through statements in
words. It also does not connect layers by itself: a theorem about a model and a
test of the code are two facts until a third connects them, and where that
third fact is missing the documents say so.
