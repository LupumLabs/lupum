# Boolean contracts on a tope

This contact emits admitted pure Boolean Rust through Vav into a source-bound
Rzk module. It checks value agreement and its restriction to endpoint inputs.
The earlier handwritten Boolean and owned-observation pilots remain separate.
There is no Squier coherence, effectful source translation, or proof transfer
between Rzk, Agda, and Lean.

## Source-bound emission and quotation

```sh
cargo +1.98.0 run --locked -p issy --features cli -- rzk emit issy/tests/rzk/fixtures/meet.rs > /tmp/Generated.rzk
cargo +1.98.0 run --locked -p issy --features cli -- rzk check-encoding issy/tests/rzk/fixtures/meet.rs /tmp/Generated.rzk
rzk typecheck /tmp/Generated.rzk issy/tests/rzk/GeneratedMeetContact.rzk
```

Use an unannotated function from the existing pure Boolean fragment. This Rzk
backend permits up to eight declared inputs, four referenced inputs (16 cases),
and four lowered conditionals. The referenced-input and conditional limits
are explicit pilot budgets prompted by costly normalization of larger obligations
in Rzk 0.11.3; they are not runtime guarantees. Source input is bounded to 64 KiB,
complete artifacts to 256 KiB. Agda contract annotations are refused; the existing
Agda CLI and macro contract semantics are unchanged. File opening uses the CLI's
existing regular-file, final-symlink refusal policy.

The module embeds fixed Boolean/endpoint support, the exact lowered conditional
tree, a reference table computed independently from the source expression, and
an exhaustive agreement witness. Case analysis splits used slots only, while
all declared slots remain explicit binders. `vav-on-endpoints` precomposes with
`vav-endpoint-bool`; `vav-endpoint-agreement` restricts the value theorem to that
domain. It supplies no unrestricted interval filler.

`GeneratedMeetContact.rzk` proves commutativity of the actual emitted conjunction,
then its endpoint exchange, diagonal, zero-face, and one-face equations. The
verifier checks the artifact against `fixtures/meet.rs` before checking this
consumer module. This is distinct from the independent handwritten `Meet` pilot.

The SHA-256 header binds exact Rust bytes, including whitespace. The structural
checker separately checks fixed support, scope, constructors, slot order,
reference values, witness syntax, and endpoint applications; it refuses extra
declarations. It does not authorize an equal-meaning replacement. Header identity
alone is insufficient. Recursion follows retained source data, never an untrusted
candidate tree. Diagnostics expose bounded kinds/offsets, not candidate text.

Vav's immutable `rzk::Module` borrows its source `Program`. After checking a
candidate, `quote()` constructs a fresh pure program preserving arity and the
lowered conditional tree. It does not recover source formatting or parse
arbitrary Rzk. `issy rzk check-encoding` explicitly reports that proof checking remains undone.
Only the separate pinned Rzk invocation establishes that a concrete module's
proofs typecheck. The Rust parser, source evaluator, renderer, and structural
checker are tested code, not a general kernel-proved Rust operational adequacy
or cross-checker interpretation.

## Replay

Use Rzk **0.11.3** and the existing pinned Agda **2.8.0.2**:

```sh
RZK=/absolute/path/to/rzk python3 issy/verify-rzk.py
python3 issy/verify.py
cargo +1.98.0 run -p vave --example diagonal --locked
cargo +1.98.0 test -p vave --example diagonal --locked
```

The Rzk verifier is separate from Cargo and the Agda verifier. It checks the
reported version, admits no holes, rejects unexpected diagnostics, and requires
each negative case to fail at its named declaration with the expected diagnostic
code and source file. It does not download a checker or attest its executable.
Install the pinned tool from the [official release](https://github.com/rzk-lang/rzk/releases/tag/v0.11.3).
The macOS ARM64 release archive used for this experiment has SHA-256
`5e0efb3781efac7ff353198c0d66d0854045fe1246e883e41e9670ad4ac99471`, matching its
published release-asset digest. No tool binary is vendored.

The Rzk replay checks 54 constant/slot modules across arities zero through eight,
four compound or budget-edge modules, and the source-bound meet fixture. It also
checks the emitted meet's geometric contact, refuses altered artifacts and stale
source, and tests eight unsupported or over-budget Rust inputs. Equal-meaning
operand exchange and altered endpoint interpretation can typecheck in Rzk while
being refused by source binding. A wrong value fails the generated agreement
obligation in Rzk as well as the structural check.

`issy/verify.py` separately checks emitted Agda functions, input binding, scope,
contract transport, and rejection controls. An Agda or Rzk proof does not become a
Lean theorem without a separate interpretation.

## The common contract

[`VavBoolSpec.agda`](../agda/VavBoolSpec.agda) defines
`meet x y = choose x y false`. Its `Meet f` record requires both:

- pointwise value agreement, `f x y = meet x y`;
- commutativity, `f x y = f y x`.

[`BooleanTope.rzk`](BooleanTope.rzk) mirrors these obligations using a two-constructor
`Bool` and a dependent pair for the contract. It proves `commute` and
`meet-contract` by Boolean elimination. The wrong-value control uses the
commutative constant-false operation, so commutativity alone cannot pass the
contract. These are independent handwritten definitions of the same operation,
not a mechanized translation between the two checkers.

## The geometric contact

The data type `Bool` and the directed interval cube `2` are separate. Define

```text
endpoint(t) = (t = 0) or (t = 1)
vertices(s,t) = endpoint(s) and endpoint(t)
```

`endpoint-bool` interprets an endpoint as a Boolean value. `meet-tope` uses tope
disjunction elimination to return false where either endpoint is zero, and true
where both are one. Its value theorem agrees with `meet` applied to the two
endpoint values; `TopeMeet` packages value agreement and exchange together.
Its exchange, diagonal, and endpoint laws check commutativity,
contraction, and the two value faces. No theorem identifies the whole interval
with two Boolean values.

A second shape, `axes(s,t) = (s = 0) or (t = 0)`, has a genuine overlap at the
origin and allows unrestricted interval coordinates along its two axes.
`axes-value` assigns false on both axes. `axes-extension` explicitly supplies a
constant extension to the whole square with this boundary. This simple filler
checks the extension interface; it asserts no general filler property.

The negative controls are checked separately after the positive module:

| Control | Required refusal |
| --- | --- |
| `WrongValue.rzk` | Constant false fails the conjunction value law. |
| `OverlapConflict.rzk` | False and true disagree at the intersection of the axes. |
| `UncoveredInterval.rzk` | Endpoint cases do not cover an unrestricted interval. |

The last control rejects this proposed definition, not every possible map from
an interval to `Bool`. The overlap control checks definitional compatibility,
not a general impossibility of replacing incompatible data by a richer model.
The files use no postulates, holes, external libraries, or Segal assumptions.
Their checker is Rzk's experimental type theory; this is not kernel validation
by Lean or Agda. The relevant reference points are Rzk's
[inductive data](https://rzk-lang.github.io/rzk/en/latest/reference/commands/data.rzk/),
[tope elimination](https://rzk-lang.github.io/rzk/en/latest/reference/tope-disjunction-elimination.rzk/),
and [extension types](https://rzk-lang.github.io/rzk/en/latest/reference/extension-types.rzk/).

## Owned effects on the diagonal

[`diagonal.rs`](../../../vave/examples/diagonal.rs) admits an actual Vav source
with two invocations and executes it through Vave's existing Affectio store
adapter. Its first invocation appends `x`; its continuation appends `y`.
Coordinate exchange produces the source that writes `y`, then `x`.
Both successful executions return cursor two. At `(false, true)`, their written
prefixes and ordered traces differ. Cursor equality does not license a rewrite
that forgets those observations.

Substitution along `delta(t) = (t, t)` makes the two admitted sources equal.
The tests compare their original and reindexed executions at both Boolean
values, with allowances zero, one, and two, and all three tail operations.
They compare the complete retained terminal observation, returned state when
present, and full store trace. Each returned token is validated against its
own store; tokens from separate stores remain foreign. No authority is copied
or identified by the comparison. Tail refusal/fault remains in the second
position: exchange swaps the two Boolean arguments, not the operations.

[`OwnedTope.rzk`](OwnedTope.rzk) independently defines a finite projection of
these executions: the ordered written bits and the terminal stop. It assumes a
fresh empty resource with allowance zero, one, or two; the first operation is
append and the tail is append, refusal after append, or fault after append.
Its outcome constructors retain exactly the number of written bits allowed
by each stop, so an impossible write-count/stop pair has no constructor.

[`FiniteObservation.lean`](../../../proofs/MinervaExtract/Desc/Vave/FiniteObservation.lean)
now proves that the generated execution realizes a matching Lean observation
schema. `realizes` includes generated source admission, fresh allocation,
preparation, and execution equations for arbitrary Boolean inputs, all three
allowances, and all three tails. `classifies` applies to any matching calls;
it checks the terminal stage and complete store trace and proves that the
stored resource prefix is exactly the observation's written bits. In particular,
the private store retains both writes after a fault.

`exchange_realizes` connects actual generated argument reindexing to reversed
observations, including admission of the mapped source; `exchange_classifies`
covers every matching exchanged call. `diagonal_execution` proves equality of the entire generated run
result on the same supplied store and handle, for equal arguments, including
startup refusals and outer failure or divergence. This compares mathematical
executions from one input; it does not duplicate a native owner.
`projection_loses_receipts` constructs two generated exhausted executions with
equal projections but unequal retained attempted-bit receipts.

The correspondence to this Lean schema is kernel checked. The Lean and Rzk
schemas are still separately handwritten: no translation or interpretation
transfers a theorem between the two checkers. Neither schema's projection
supplies retained rewriting evidence.

| Allowance | Projected behavior |
| --- | --- |
| Zero | No write; first invocation refuses allowance. |
| One | First write persists; tail refuses allowance. |
| Two | Both writes persist; tail returns, refuses, or faults. |

The Rzk observation omits packet witnesses, handles, keys, epochs, remaining
allowance, and private state. It is neither an interpreter for arbitrary Rust
callbacks nor the complete extracted Affectio semantics. The native test
`the_write_and_stop_projection_forgets_refused_arguments` makes this omission
observable: exhausted off-diagonal runs have the same write/stop projection
but different attempted bits in their returned witnesses. Accordingly,
`exhaustion-erases-arguments` is only a projection equality. The diagonal is a
sufficient agreement region; it is not claimed to be the maximal one.

On the endpoint tope, `diagonal-agreement` proves projected agreement at
`(t, t)` for every modelled allowance and tail. `observation-prism` supplies an
extra unrestricted interval parameter `u`, with forward observation at `u = 0`
and reverse observation at `u = 1`. Its body is constant in `u`; the boundary
values coincide after diagonal substitution. The domain embeds into the
three-coordinate space as `(t, t, u)`, with `t` restricted to endpoints. This
is an explicit extension on that restricted domain, not a filled unrestricted
three-cube, a retained rewriting comparison, or a general Segal property.
The Rzk shape restriction is not identified with an upward-closed phase of
the profile model. That connection requires its own interpretation and
persistence law.

Three additional negative controls reject equal write orders off the diagonal,
rollback of the faulting write, and the proposed constant prism with unequal
off-diagonal boundary values. The last refusal concerns this candidate filler;
it is not a theorem that every possible extension is impossible.

The owned Rust and Rzk checks still replay independent definitions. The pure
Boolean emitter above does not establish native-to-Rzk adequacy for owned
operations or a proof-backed runtime optimization. The next owned bridge should
connect the extracted Lean observation relation to an explicit Rzk representation,
then retain whichever packet and ownership evidence a proposed effectful rewrite
actually needs. The scope is small enough
to test that relation before adding a new source constructor.

## Toward retained rewriting cells

[`VavRewriteSpec.agda`](../agda/VavRewriteSpec.agda) now supplies a raw retained
rewriting experiment over the existing scoped terms. It keeps steps and sequences
as endpoint-indexed data before interpreting them as Boolean equalities. The
[replay and boundary](../../README.md#retained-pure-rewriting-experiment) cover
pure substitution, nested contexts, nonlinear residual reductions, an emitted
term contact, and four rejection controls. Selected comparison generators and
pasting are data. The separate
[`VavComparisonSpec.agda`](../agda/VavComparisonSpec.agda) normalizes vertical
units and pasting and proves an interpretation property while retaining action
labels. Opposite whiskering orders remain distinct after normalization.
[`VavComparisonEquations.agda`](../agda/VavComparisonEquations.agda) now
characterizes the structural equations by equality of normal forms and proves
invariant observation descent. Its equation evidence remains proof relevant
and lives in `Set₁`. This is completeness for the specified structural theory,
not confluence of term reduction or a Squier completeness theorem.
[`VavComparisonTarget.agda`](../agda/VavComparisonTarget.agda) interprets these
comparisons in supplied indexed vertical targets. Atomic interchange is a
separate target capability: a counting target admits it, whereas the faithful
chain target provably cannot. This does not provide general horizontal
interchange, hom-set truncation, or higher coherence.
[`VavComparisonAction.agda`](../agda/VavComparisonAction.agda) supplies each
substitution/context/whiskering map with vertical unit/composition and atomic
compatibility laws, deriving fold equivariance. Such maps can transport an
existing interchange equality; action-composition and action/whiskering
compatibility remain separate from that mapped equality.
[`VavSquareCoherence.agda`](../agda/VavSquareCoherence.agda) states the next
boundary explicitly: dependent endpoint alignment precedes equality of the
transported and chosen canonical square witnesses. Counting supplies both;
the faithful chain model fails alignment. The counting example does not
construct nontrivial higher paths, and no general witness-coherence theorem
for arbitrary targets is asserted.
[`VavWitnessCircle.agda`](../agda/VavWitnessCircle.agda) distinguishes a circle
loop by a Boolean double cover using built-in `Glue`.
[`VavHigherWitness.agda`](../agda/VavHigherWitness.agda) then provides a target
with distinct interchange witnesses. With fixed identity action maps and fixed
alignments, both reflexivity and a uniform nontrivial loop are coherent and
provably distinct choices, while a substitution-label-based
choice is provably incoherent already under identity substitution. This is a
countermodel for arbitrary supplied witness choices. Its value interpretation
still forgets source labels/order; it is not an interpretation of execution or
a claim that every choice of alignments fails.

[`VavComparisonProduct.agda`](../agda/VavComparisonProduct.agda) combines targets
and projects their folds, actions, interchange, alignments, and chosen coherence
under the stated componentwise hypotheses.
[`VavObservedWitness.agda`](../agda/VavObservedWitness.agda) retains normalized
source-chain observations alongside a nontrivial circle loop. Its retained
factor still forbids unrestricted interchange and the full alignment family.
A separate counting/circle product admits distinct coherent choices and retains
the fixed-parameter twisted obstruction. Thus higher witnesses can coexist
with observations, but do not establish that those observations permit a
proposed comparison. This is not an execution interpretation.

The `AtomicSquare`, `TransportedSquare`, and `LocalCoherence` interfaces also
support individual supplied squares without requiring unrestricted interchange.
[`VavSelectiveSquare.agda`](../agda/VavSelectiveSquare.agda) records ordered
primitive constructor kinds while forgetting parameters and action wrappers.
Equality of the two kinds is necessary and sufficient for a square in its
kind-word/circle product; a root/duplication pair is rejected. Two uniform
finite-data witness choices interpret to local witnesses coherent under all four
actions, and their witnesses on a root pair are proved distinct. Admission alone does not make the twisted choice
coherent. This observation is a pure comparison model, not an execution or
source-admission policy, and no geometric cell assembly is proved.

No nerve or Rzk interpretation is supplied. The existing Boolean function carrier
is a set: comparing semantic equality proofs alone cannot retain the distinct
rewrite histories that a Squier presentation is meant to relate. The current
Lean cut-coherence pilot likewise equates parallel proof-irrelevant equalities;
it is not that presentation.

A prospective dimension convention is:

| Dimension | Intended data |
| --- | --- |
| 1 | Composable syntax in a specified presentation. |
| 2 | Rewrite steps and sequences, with source and target. |
| 3 | Specified comparisons between parallel rewrite sequences. |
| 4 | Comparisons between parallel pastings of those comparisons, if required. |

Vav's scoped Boolean trees are not already the strings of a 2-polygraph. The
encoding must account for variables, contexts, substitution, and multi-input
constructors before importing a string-rewriting theorem. Coordinate maps from
Affectus describe shapes; Cubical contract transport describes semantic witness
transport. Neither alone supplies the rewrite presentation. Effectful
interpretations will additionally need their full-action and witness-preservation
laws. Disjoint syntax positions do not by themselves establish that effects
commute.

Alleaume and Malbos's [Coherence of string rewriting systems by decreasingness](https://arxiv.org/abs/1612.09193v2)
is relevant at this boundary. Theorem 3.2.1 assumes strict decreasingness, a
labelling compatible with contexts, and Peiffer decreasingness relative to the
chosen completion. The decreasing completion includes generating confluences
for critical branchings and a loop extension (Definition 3.1.3). Corollary 3.2.3
retains context and Peiffer hypotheses for the quasi-convergent case. Section 3.3
warns that a finite decreasing presentation can still have an infinite completion.
The completion works in a free (3,1)-category; its formal inverses do not
supply runtime reversal of an effect. These are proof obligations, not
consequences of drawing a third coordinate.

The implemented branching is `branch true t t`: the true-branch rule and the
identical-branches rule both reach `t`, through distinct retained rule applications.
The experiment supplies their comparison and preserves the distinction under
contexts and pure substitution. Dropping evaluation of a condition still needs
separate justification once conditions can have effects or retain history.

An additional dimension is available for comparing coherence witnesses once we
have identified a real pair of parallel pastings. It does not guarantee such
comparisons exist. The Agda parameter interface now proves identity/composition agreement for
all four action families on the selective target, with dependent transport of
both terms and both routes. Its derived path comparisons preserve either
selected witness. These are not Rzk theorems: the next boundary is compatibility
with the canonical local-square alignments and comparisons between their
pastings, followed by an interpretation into the chosen geometric target.
The current raw syntax deliberately distinguishes a primitive comparison from
its identity-prefixed pasting. General completion and a finite higher presentation
remain separate decisions.
