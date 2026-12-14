# Issy literature questions

This is a focused research agenda, recorded on 2026-09-14. The sources below
inform future admission rules; they do not certify this implementation.
Canonical resources and the current pure inference contracts can proceed
without choosing a general dependent effect calculus.

## Decision order

An external review should return a comparison of viable representations, one
worked example, at least one counterexample, and the precise preservation laws
still needed locally. Prioritize questions by the boundary they unblock:

| When | Unanswered question | Concrete acceptance example |
| --- | --- | --- |
| Next external certificate experiment | Can an explicit Isabelle export be decoded and replayed against the same subject without trusting prover success as local evidence? | Preserve the two-input selector's bytes, arity, and complete outcome table; reject changed or malformed certificates. |
| Before promoting Rust proof terms | Which bounded scope representation preserves occurrences and fits the pinned Charon/Aeneas translation? | Two equal-typed slots carrying 7 and 9 remain distinct through introduction and substitution. |
| Before closure captures | How do staging, capture evaluation, and ownership interact? | Capture expressions execute once in the declared order, including unused captures; compare refusal and borrow behavior with an explicit Rust reference program. |
| Before Isabelle export | What judgment should Isabelle prove about a Vav program? | Preserve the actual witness and dependent package for one admitted quotation, with explicit input assumptions. |
| Before reporting checked proof status | Which evidence must be reconstructed or replayed, and against which context? | Changing the program, capture slot, scope, or relevant theory configuration invalidates the prior evidence. |
| Before authority-bearing terms | Which uses belong only in types, which execute, and which may consume authority? | `n : Nat`, `x : Fin(n)`, and two distinct authority tokens of equal type survive lawful substitution without implicit duplication. |
| With the concrete dCBPV prototype | Which dependent sequencing rules support its actual effects? | The second vector computation depends on the first returned witness and length; refusal, outer failure, and divergence stay distinct. |

The first two questions guide the next implementation. The others should be
settled before their corresponding language or evidence boundary is introduced.
Research can challenge a statement or suggest a representation; the repository's
Rust/model/owner correspondence still requires its own proof.

## assessment, 2026-09-14

The supplied exact-subject report resolves enough of the judgment question to
choose the next experiment. Prefer an explicit object-language subject and
narrow local replay, with reusable program evidence separated from binding to
actual runtime inputs. This is an implementation direction, not evidence that
the current frontend, scope probe, or Rust execution satisfies that contract.
The report and its supporting artifacts remain intentionally untracked in
`docs/lit-review/` in the original checkout.

### Evidence and qualifications

The bundle's six SHA-256 entries match, and rerunning its Python script passes
30 groups containing 359 finite instances. These checks exercise proposed
equations and mutations, not Rust, Lean, Isabelle, or the extraction pipeline.
In particular, `check_instance` compares two supplied records and recomputes
the selected Boolean. Matching records with arbitrary unbound owner keys pass.
Its owner test therefore demonstrates a distinction in toy data, not live
owner binding. Resource-key cardinality likewise does not prove a usage rule.
The report acknowledges these limitations; they remain local proof obligations.

Primary-source checks support the important boundary distinctions:

- The [Isabelle implementation manual](https://isabelle.in.tum.de/website-Isabelle2025/dist/library/Doc/Implementation/Logic.html)
  describes replay of full proof terms through its primitive kernel and
  transitive oracle inspection. That is checking inside Isabelle's theory
  context, not translation into Lean or correspondence with executed Rust.
- The [Aeneas borrow-checking paper, Theorems 4.1 and 4.2](https://arxiv.org/html/2404.02680v2)
  relates specified symbolic, loan-based, and pointer-language semantics under
  its premises. It does not discharge this repository's source extraction,
  primitive implementations, compiler, target, or allocation assumptions.
- Vákár's [2017 thesis, Theorem 5.3.11 and Remark 5.3.12](https://arxiv.org/pdf/1706.07997#page=230)
  gives limited subject reduction between configurations with the same stack,
  excluding printing, global state, and erratic choice. Its proof permits
  intermediate untypable bind stacks. The additional conditions discussed for
  those effects are necessary; general sufficiency is left uncertain. This is
  weaker than an unconditional single-step preservation theorem. The report's
  earlier theorem locator refers to Theorem 10 in the
  [2016 PDF](https://arxiv.org/pdf/1603.04298v1#page=12); the converted HTML has
  different numbering.

### Adopt the contract, derive the API from the proof

The first subject is an admitted two-Boolean definition selecting its second
parameter, with no input precondition:

```text
definition second (first :: bool) (second :: bool) where second
P = parameter 1
Γ = [Bool, Bool]
∀ b0 b1, evaluate(P, [b0, b1]) = Returned(Ok b1)
```

Positions above count all program parameters. In Vav's evaluator API this is
`core.evaluate (Parameter 1) b0 [b1]`: slot zero is the head `b0`, and slot one
reads element zero of the capture slice. Thus `[false, true]` must return
`true`. This is arity two, not a head plus two captures at arity three.

The outcome notation is schematic. The selected extracted Boolean evaluator
returns `Aeneas.Result Bool`; ordinary Rust refusal belongs to admission or a
later guarded program. Do not add an artificial execution error to this body.
The milestone must prove totality and the exact returned bit for all four
environments, including the two that distinguish positions. Successful-run
soundness alone cannot establish this complete behavior contract. Replaying
evaluation derivations needs coverage and a total deterministic reference
semantics to exclude additional outcomes; the same argument will not suffice
for an arbitrary recursive or nondeterministic extension.

Use the existing [indexed lowering contract](../proofs/Vav/Vav/Contract.lean),
[quotation construction](../proofs/Vav/Vav/Quotation.lean), and
[ordered evaluator relation](../proofs/Vav/Vav/Evaluation.lean). The latter
explicitly relates a head value and capture slice to the indexed environment.
The Boolean quotation retains code and checked bytes; it does not own runtime
captures. Live binding is a separate obligation. The existing
[vector capture](../vav/src/vector.rs) accepts a unary body; it must not be
presented as an existing two-capture API. Exercise owner retention separately
through that unary boundary or the existing two-slot
[record binding](../vav/src/record.rs).
Record binding receives its witness and Boolean readout separately; their
semantic relation remains a caller premise. The Boolean evaluator's capture
relation proves ordered values, not native owner provenance or authority.

The scoped-term candidate is now public as `belle::term`. Its erasure to
`Theorem` is one-way. Lean proves its constructor and substitution
correspondence. This exact judgment can still add public proof constructors.
The Boolean subject experiment can proceed using Vav's existing indexed terms;
it need not wait for a general retained-proof API. This refines the previous
sequence without widening the implication kernel or inventing Vav judgments
as string atoms.

Prove the selected source-to-IR and generated-model links explicitly. A fixture
showing Belle's projection or a proof about Vav's numbered source is not a
general Belle parser theorem. Extract and relate the emitted operation when
claiming generated Rust behavior; proving that an emitter returned particular
text does not prove execution of that text. Report an IR-only or model-only
milestone accurately until the remaining links are supplied.

### Preparation precedes execution

The [existing dependent result boundary](../proofs/MinervaExtract/ResultModel/Dependent.lean)
attaches supplied evidence to the actual generated return and proves erasure
for ordinary refusal, outer failure, and divergence. This semantic equation
does not justify a fallible runtime proof search after executing the program.
Such a wrapper could introduce a timeout, refusal, allocation failure, or
second capture evaluation that the original program never had.

Prepare reusable evidence before execution. Bind it to the already evaluated
inputs, then attach evidence through an erased or separately proved nonfailing
operation. A fallible post-execution checker needs a distinct outer attempt
result and cannot inherit strict execution-erasure claims. Proof-checking
timeout or cancellation is not an outcome of the object program. Failed
binding must return owned inputs or leave borrowed inputs unchanged according
to the selected API's contract.

Retain actual owner references where existing Vav APIs already do so. Add a
generative brand only if independently stored handles create a real identity
problem; a shared lifetime or equal payload does not solve that problem.
Reusable logical evidence may be copied. Copying it must not duplicate an
owned environment or authorize a resource operation. At-most-once use still
requires the capability and transition proofs; Rust's destructor limitations
alone do not establish it.

### External checking and later dependencies

Prefer a small object certificate checked against the expected subject by a
proved Lean replayer. Isabelle can provide proof authoring and search while
local acceptance depends on the admitted object rules. An external exit code,
printed theorem, or digest cannot create that status. This route does not
establish the historical claim that Isabelle checked the theorem; record that
provenance separately when supported by the process boundary.

The first four-case proof can be constructed directly in Lean. A finite table
and its local coverage check are enough to test the proposed replay boundary;
Isabelle contributes an integration test here, not otherwise unavailable proof
power. Add its explicit process/export round trip after local soundness and
wrong-subject rejection. Preserve the repository's exact axiom audits and
tool pins. The report's illustrative native profile, zero-additional-axiom
goal, process budgets, and generic status/profile types are not adopted as
existing contracts or ready public schemas.
The reused checked-lowering and quotation laws have guarded dependencies on
`propext`, `Classical.choice`, and `Quot.sound`. Record the exact transitive
dependencies of each new replay and composition theorem; reusing these laws
does not provide an axiom-free certificate path.

For the first dependent continuation, keep the actual returned witness and
full package inside a fixed outer result type. Ordinary sequencing can carry
`Σ a, B a` without allowing result types to depend on an unevaluated computation.
If `a` carries authority consumed by the continuation, that package must retain
only an allowed observation or the actual residual capability, not a duplicate
of `a`. Compare stronger dependent sequencing only against the concrete dCBPV
machine and effects, with an explicit preservation proof.

Reuse current bounded vector and record representations. Replacing them with
fixed-capacity arrays merely to match the report would add unrelated API and
representation changes; allocation availability remains an explicit native
assumption until a separate operation-specific contract addresses it.

The exact model experiment is implemented in
[`Issy.Subject`](../proofs/Issy/Issy/Subject.lean) and
[`Issy.Replay`](../proofs/Issy/Issy/Replay.lean). The generated quotation/evaluator
sequence returns the second input for every Boolean pair. Replay accepts only
Vav-checked subject bytes and a complete four-field outcome table, returning
the corresponding indexed lowering and result relation. It is total in the
model and preserves typed refusals; named negative contracts reject wrong
arity, first-slot bytes, and a wrong output. Missing or duplicate rows are
excluded by the Lean type and now enforced by the transport decoder below.
Forty-seven guards record the exact existing standard-axiom dependencies.

Belle integration tests also compile the emitted Rust and exercise Vav's
record binding for all four pairs. They do not close the general parser/emitter,
record witness/readout, or native owner-adequacy obligations. Reordered inputs
require a new instance or proved transport; the universally quantified template
remains reusable. The pinned process contact below is separate; no public proof-status API is implemented.

The next composition is also implemented in
[`Issy.Bound`](../proofs/Issy/Issy/Bound.lean). Vav's additive `bind_boolean`
derives readout from the borrowed Boolean witness, and its extracted equation
closes that source premise for this specialization. The exact record retains
its witness, code, captures, label, dependent length, and complete entry behavior.
The prepared continuation retains that actual record in its returned pair;
selection and certification erase exactly, including capture-count refusal.
Twenty-nine module guards and the Vav binding guard retain the existing standard
axiom profile. Rust tests exercise pointer retention and unchanged borrowed
inputs; the value-based model does not establish native pointer identity or
authority consumption.

The selected emitted-operation contact is implemented in
[`Issy.Emitted`](../proofs/Issy/Issy/Emitted.lean). The runner compiles and extracts
the Rust file produced by Belle, checks its actual Vav quotation metadata, and
proves agreement with the subject, replay, certification erasure, and complete
record continuation. A wrong emitted projection is re-extracted and rejected
by both native and Lean checks. Wrong arity and first-slot bytes fail the exact
metadata equations. No new primitive assumptions or production APIs are added;
general frontend correctness and native translation adequacy remain open.

The [bounded transport boundary](../proofs/Issy/README.md#bounded-certificate-transport)
now extracts the production Rust decoder. Its borrowed candidate is untrusted;
Lean proves totality and exact successful framing, then retains that candidate
and raw packet in the indexed replay evidence. Twenty-seven guards retain the
standard axiom profile. The concrete packet is admitted and replayed; transport
refusals and semantic refusals remain distinct. Native tests exercise valid
packet round trips and refusal classification; general completeness and exact
transport-error classification are not new formal claims. The additive version-one schema introduces no prover capability
or Rust proof-status API.

The [pinned Isabelle contact](../proofs/Issy/README.md#pinned-isabelle-contact)
now retains the theory, installation pin, exported packet, theorem statements,
and reproducible local provenance. Native controls and `Issy.Isabelle` replay
the actual export against the selected subject. A different internally valid
selector is proved and exported by Isabelle, then rejected by both controls.
Process success and statement hashes never create local semantic evidence.
Public capture/proof syntax still needs its admitted representation and general
correspondence. No further broad literature survey is needed for this contact.
Targeted review becomes useful if a concrete certificate rule or effect defeats
the proposed local proof.

## Dependent sequencing

Which dependencies may a continuation's type retain from an effectful result?
Vav has concrete owned sequencing fragments, not a general effectful typing
judgment. Matthijs Vákár's
[*An Effectful Treatment of Dependent Types*](https://arxiv.org/html/1603.04298v1)
distinguishes dCBPV− from dCBPV+, which adds dependent Kleisli extension. The
stronger system requires additional conditions for some effects and subject
reduction. This provides alternatives to evaluate, not a choice already made
for Vav's refusal and authority behavior.

Before the dCBPV milestone, formalize one two-call vector program whose second
result type depends on the first returned length and witness. Compare the
admissible judgments under both systems. Include first-call refusal, outer
failure, and divergence; do not prove only the successful branch. An external
review should assess the smallest sequencing rule that supports this example
and remains closed under substitution and reduction.

## Usage, erasure, and authority

Which variables are reusable evidence, computational data, or authority that
may be consumed at most once? Robert Atkey's
[*Syntax and Semantics of Quantitative Type Theory*](https://bentnib.org/quantitative-type-theory.pdf)
uses semiring usage annotations and separates runtime use from availability
in types. Its substitution discipline is relevant to dependent witnesses;
it does not prescribe Vav's authority policy or a particular affine calculus.

Before admitting authority-bearing Issy judgments, compare an explicit split
context with a usage-annotated context on `n : Nat`, `x : Fin(n)`. Check type-only
use of `n`, one use of `x`, duplication, and dropping. Repeat with distinct
authority tokens of equal type. Research should identify the substitution and
erasure obligations each representation imposes. Formula equality alone must
never license authority contraction.

## Retained binder and proof identity

What information can elaboration safely erase? The
[Isabelle/Pure implementation manual](https://isabelle.in.tum.de/website-Isabelle2025/dist/library/Doc/Implementation/Logic.html)
describes de Bruijn bound variables, implicit proof terms, reconstruction, and
replay through primitive inference. These are useful reference boundaries,
but Isabelle's reconstruction machinery is not evidence that Issy's current
proof-erased sequents can recover computational witnesses.

Before the macro, retain two equal-typed slots returning 7 and 9; exercise
alpha-renaming, substitution, and sequent erasure. The existing Lean examples
already distinguish these values. An external review can compare bounded
de Bruijn and intrinsically scoped representations and challenge the proposed
Rust admission relation. The criterion is preservation of the actual selected
witness, not just preservation of its formula.

The source audit identifies existing owners to reuse:
[typed variables and renaming](../proofs/Minerva/Minerva/Issy/Context.lean),
[witness-preserving regressions](../proofs/Minerva/Minerva/Issy/Examples.lean), and
[Vav's ordered telescope](../vav/src/telescope.rs).
Rust `Theorem` loses occurrence identity by formula deduplication; Boolean
`Program` retains positional code but no capture owner or proof certificate.
The retained term should keep its checked scope, with erasure to the logical
sequent as a one-way operation. Compare bounded de Bruijn indices, levels, and
scope-branded handles against the same example and the actual extractor before
choosing the public construction API.

## Isabelle judgment and evidence checking

Should the first export define Vav syntax and evaluation as an object language
in Isabelle/HOL, or introduce a smaller custom judgment framework over Pure?
Which representation preserves Vav's dependent witness and owning quotation,
and what correspondence relates it to the existing Lean semantics?

Pure distinguishes term functions, term quantification, and proof implication.
Its proof objects are irrelevant to propositions; they cannot occur inside
propositions. Its proof checker reconstructs and replays primitive inferences
in a theory context. These distinctions matter when the Vav result contains
computationally relevant witnesses.
[Isabelle/Pure logic and proof terms](https://isabelle.in.tum.de/website-Isabelle2025/dist/library/Doc/Implementation/Logic.html)

Ask the review to spell out the first exported judgment, its theory assumptions,
and the required local adequacy theorem. Separately compare kernel replay,
proof-producing translation, and translation validation for the export boundary.
The experiment must reject an otherwise valid proof attached to different code
or captures, and account for nested theorem assumptions and oracle dependencies.
A proof digest identifies an artifact; it does not establish its semantic claim.

## Source and owner adequacy

The sources above do not establish correspondence between Rust, its generated
Aeneas model, and an actual Vav quotation. This remains a local proof obligation.
At the exact-quotation milestone, try to attach an otherwise valid result to
different source bytes, scope, or owner. The indexed judgment must reject each
substitution and preserve every result layer. External review should audit that
statement and the declared translator/primitive assumptions; it cannot replace
the repository-specific correspondence proof.

## Captures, staging, and two code generators

The macro is intended to capture Rust values and emit Rust execution code and
Isabelle proof material from one admitted program. What relation must connect
these outputs, and which captures are symbolic parameters versus values
specialized at generation time? The initial design quantifies over runtime
inputs; it does not assume the macro can inspect them during compilation.

Before selecting the capture IR and export protocol, commission a focused review
of typed quotation/antiquotation, cross-stage persistence, and verified or
translation-validated code generation. Require small examples with two
equal-typed captures, a side-effecting capture expression evaluated exactly once,
a borrowed owner, and an input rejected by a theorem's precondition. Check
alpha-renaming and substitution in both outputs. Also replace one emitted Rust
operation or capture binding while keeping the Isabelle file unchanged: the
evidence-binding check must reject that pair. None of the sources reviewed above
establishes this Rust/Isabelle correspondence; it needs a dedicated design and
implementation proof, not an analogy to Isabelle's own proof replay.

Kiselyov's [MetaOCaml system description, §5](https://okmij.org/ftp/meta-programming/design-10.pdf)
distinguishes sharing values with generated code in a live process from
serializing them for independent execution. The staged closure separates code
from its environment; export can instead expose parameters. This supports
evaluating symbolic capture parameters as the initial Issy export design.
Concrete-value specialization needs a separate serialization and model relation;
arbitrary Rust ownership does not follow from MetaOCaml's representation.

Tan and Wei's [staging-preservation study, §§5–6](https://arxiv.org/html/2606.30854v2)
shows why well-typed generated code also needs an evaluation-order argument.
Their preservation theorem relates generated code to stage erasure, and their
mutable-store extension confines store effects to the second stage. Use those
conditions to challenge the capture design and its reference-program tests.
They do not establish a general dependent or authority-bearing effect model for
Vav, or prove that a Rust/Isabelle backend pair agrees.
