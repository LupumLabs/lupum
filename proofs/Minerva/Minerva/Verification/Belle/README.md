# Belle named-formula, theorem, kernel-history and scoped-term correspondence

This subject proves handwritten correspondence for the captured production Belle
named-formula compiler, its reached theorem-subject branch, and selected kernel
rule histories. The interpretation capture starts at `Subject::Formula`; a
separate local Belle capture selects actual `Theorem::assume`, `introduce` and
`eliminate` calls, scoped constructors and `Term::erase` under the same generated
family.
Generated nominal Belle carriers, foreign interfaces, and structural transport
to canonical Issy carriers belong to `MinervaExtract/Belle/NamedFormula`.

`Source.Admitted` requires faithful caches and native resource bounds on the
explicitly transported source. `Resolution.Resolved` records each source atom
occurrence's successful foreign String dereference and its position in the
ordered unique vocabulary. It assumes neither global String/Str correspondence
nor source-to-program semantics.

`Program` proves validity and meanings of arbitrary existing prefixes in the
caller-owned Intuit node buffer. `Layout.Postorder` records every emitted source
occurrence and the actual bounded scalar operands. `Lookup`, `Compiler`,
`Atomic`, and `Lowering` derive the appended layout, root meaning, exact work,
earlier-root preservation, and unchanged storage outside the appended interval
from actual generated returns. Lookup covers found, unknown, and refused results
with their exact remaining comparison budgets.

`Interpretation.interpret_formula_returned` starts at the complete production
Formula-subject return. It retains the returned owner, subject, vocabulary,
validated nonempty Intuit program, writeback, tail, exact postorder layout, and
charged work. Successful work is `2 * node count + comparison work`: one visit
per source node, the vocabulary entries compared at each atom occurrence, and
one final Intuit validation traversal.

`TheoremLowering` recovers the ordered hypothesis calls from the captured balanced
recursion. Each hypothesis retains its own source admission, occurrence-local
resolution, `Postorder` segment and root meaning; later formulas preserve earlier
roots. The conclusion follows the hypotheses in the same buffer and allowance.

`TheoremInterpretation.interpret_theorem_returned` starts at the complete actual
`Subject.interpret (.Theorem source)` success. It retains the exact source,
vocabulary, ordered hypothesis roots, per-formula layout, conclusion meaning,
validated nonempty program, actual lowering trace and writeback. The returned
full storage keeps its original length and every node beyond the emitted prefix.
Work is `2 * theoremNodes source + comparisonSum targets + comparisonWork conclusion`,
including final validation of the whole program. Empty hypotheses have an empty
root list and a conclusion-only layout. This is success correspondence under the
actual return premise, not a total characterization of refusal behavior.

`TheoremSemantics.interpret_theorem_forcing` additionally consumes canonical
`Issy.SequentValid (Belle.NamedFormula.Source.toCanonicalTheorem source)` for
that exact source. The same occurrence-local resolution and unique vocabulary
derive a consistent indexed atom substitution, then reuse
`Minerva.Integration.IssyIntuit.sound`. If every actual hypothesis root is forced
at a world, the returned program's conclusion is forced there. The substitution
may merge distinct source strings; target hypotheses need not remain distinct.
No global String/Str fidelity or primitive injectivity assumption is added.
Successful interpretation of an arbitrary generated theorem record does not
establish derivability.

`KernelTransport` relates the complete captured assume, introduce and eliminate
results to the existing canonical Issy rules in both directions. Structural
transport preserves cached node counts and depths, ordered contexts, every inner
rule-error variant, outer Aeneas failure and divergence. Formula cloning and
equality retain malformed caches; implication construction and application,
membership and ordered context merge also transport their complete results.
These laws apply to raw generated values without formula admission and do not
assert that every call succeeds.

`KernelHistory` records only successful selected rule returns. Assumption inputs
and discharged premises require the existing formula admission. Its
`to_inferred` theorem constructs canonical `Issy.Inferred` for the exact
transported theorem record, and `valid` reuses `Issy.Inferred.valid` to establish
its exact ordered sequent. `interpret_kernel_history_forcing` supplies this
validity to the existing theorem interpretation proof, retaining the actual
returned owner, hypothesis roots, conclusion, work and storage tail.

`TermErasure.TreeTyping` associates the actual generated tree with an ordered
scope. Each variable has the exact slot lookup and an admitted cached formula;
each introduction has an admitted domain and its actual successful
`Formula.implies` cache equation; each elimination has its actual successful
`Formula.apply` cache equation. The predicate assumes no erasure result, kernel
history or bound on subtree support. `tree_returned` and `term_returned` invert
actual successful erasure returns to construct `KernelHistory` for the exact
returned theorem, retain the advertised conclusion and put every returned
hypothesis in the supplied scope. `interpret_erased_forcing` composes this result
with the existing theorem interpretation forcing adapter.

`TermConstruction.Typed` combines `TreeTyping` with admission of every scope
entry, including unused entries. Actual public variable, introduction and
elimination successes preserve this invariant and retain exact scopes,
conclusions and reached cache equations. Admission of an unused head is necessary:
introduction can turn that head into a domain even when the body never uses it.
`Typed` does not certify structural tree node/depth caches or include an erasure
result, support bound or native constructor-origin claim. The returned-field
contracts separately recover actual constructor arithmetic and size checks.

`TermInstantiation` proves preservation for actual shifting and replacement below
arbitrary binder prefixes. Variables retain positional lookup even when formulas
are equal; shifting keeps an argument's bound slots fixed and moves its free
slots past the body's binders. Actual recursive success supplies the scalar
equations. These lemmas require no public 32-slot cap on internal prefixes and
no used-support bound. Public `instantiate_typed` composes the result with exact
source/argument scope and conclusion checks. `instantiate_erased_returned` and
`interpret_instantiated_forcing` additionally consume the actual erasure success
and reuse the existing history and interpretation result.

The raw introduction, elimination and public erasure equations preserve typed
rule refusals, outer failures and divergence in source order. Public
`Term::erase` maps an inner rule refusal to the source panic. These contracts
establish no erasure totality. Root scope and tree-size bounds do not establish
a bound on used support at every subtree; a maintained native instantiation
test has a 46-slot internal context. Scope containment does not retain used-slot
identity: equal formulas merge, and introduction discharges every matching
formula.

`Columns` specializes the vocabulary to P and Q. `Contact.columns_formula_contact`
discharges the existing `CanonicalFormulaContact` premise from actual compiler
success. `Observer` composes this result with the full generated observation and
followup returns, including retained fields, errors, receipts, and forcing
transport. `Examples` gives actual repeated-atom lowering and production returns,
a nontrivial existing prefix and tail, and regressions rejecting a missing
occurrence or a shared right operand.

`TheoremExamples` gives complete successful returns and correspondence packets
for empty hypotheses, three ordered hypotheses and an arbitrary atomic theorem
record. It checks exact roots, layouts, work and preserved tails, plus concrete
storage and work refusals. The atomic record succeeds while its emitted
conclusion is unforced in an explicit model; this generated-record control claims
no native constructor provenance.

`KernelExamples` proves the six actual rule returns for
`[Q → R, P → Q] ⊢ P → R`, constructs their successful history, and derives forcing
for the emitted conclusion from all actual hypothesis roots. Interpretation
emits nine nodes with roots `[2, 5]` and work 30. Work 29 refuses after emitting
the whole prefix; retrying from that actual returned buffer with work 30
succeeds and retains the two excess slots. Controls distinguish outer arithmetic
overflow from inner size refusal, preserve malformed clone caches, reject a
matching premise with different caches, remove every exact discharged occurrence,
and retain ordered merge behavior.

`TermErasureExamples` exercises actual scoped construction and instantiation,
erasure and its connection to the existing implication-chain interpretation.
Its witness has actual constructor returns and a discharged structural admission;
its typing now follows all eight calls through the preservation contracts.
Named controls replay substitution through body and argument binders, distinguish
equal-formula positions, and expose the unused-unadmitted-head requirement. The
large control uses actual public variable calls, fifteen argument introductions,
fifteen body introductions and public instantiation: the root scope has sixteen
slots while the substituted leaf has a forty-six-slot internal context.

The permitted boundary is specific Belle generated-model leaves, Intuit program
validation, canonical Issy resource, kernel-preservation, syntax and integration
leaves, the existing Issy observation/followup correspondence, and list uniqueness
and pointwise relation libraries.
`verify-lean.sh` checks the exact owned leaf and import inventory, including each
intermediate Belle leaf and reused canonical dependency, plus all thirteen
generated artifacts. The public verification umbrella imports `Observer`,
`TheoremSemantics`, `KernelHistory` and `TermInstantiation`; the latter exposes
`TermConstruction` and `TermErasure`, while `KernelHistory` exposes
`KernelTransport`. All four example leaves are built separately and excluded
from public imports. The twenty-four handwritten leaves retain 232 exact public
theorem guards. Existing formula and observer leaves retain 73, the four
`Theorem` leaves retain 71, the three `Kernel` leaves retain 46, and the four
scoped-term leaves retain 42: `TermErasure` has six, `TermConstruction` eighteen,
`TermInstantiation` seven and `TermErasureExamples` eleven. The five generated leaves have forty guards,
including twenty-one representation laws. Build and check this family from
`proofs/`:

```sh
./verify-lean.sh Minerva.Verification.Belle.Examples \
  Minerva.Verification.Belle.TheoremExamples \
  Minerva.Verification.Belle.KernelExamples \
  Minerva.Verification.Belle.TermErasureExamples Minerva.Verification
```

| Specific import | Public contract |
| --- | --- |
| `Minerva.Verification.Belle.Observer` | Actual formula compilation composed with observation and followup |
| `Minerva.Verification.Belle.TheoremSemantics` | Forcing from exact canonical sequent validity and actual theorem interpretation |
| `Minerva.Verification.Belle.KernelTransport` | Complete rule-result equality and equivalence with canonical Issy rules |
| `Minerva.Verification.Belle.KernelHistory` | Successful selected calls to exact derivability, validity and interpretation forcing |
| `Minerva.Verification.Belle.TermErasure` | Actual successful scoped erasure to history, advertised conclusion, scope containment and interpretation forcing under structural admission |
| `Minerva.Verification.Belle.TermConstruction` | Exact successful scoped variable, introduction and elimination returns preserving structural typing and scope admission |
| `Minerva.Verification.Belle.TermInstantiation` | Actual shift, replacement and public instantiation preservation under arbitrary internal binder prefixes, composed with successful erasure and forcing |

Every public theorem guard admits only its exact existing foundation axioms. The
captured generated-model proofs do not establish native compiler or Rust borrow
translation adequacy. Discovery of native invocations, native owner/borrow
association, String conversion, allocation, machine bounds and bounded recursive
stack use remain explicit boundaries. Native-origin `Theorem::clone` histories,
native constructor reachability and erasure totality remain outside this slice.
