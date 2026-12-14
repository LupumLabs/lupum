# Dependent sequencing: target, existing result, remaining gap

**Question:** when can a continuation defined over pure returns extend uniformly
over effectful computations, while preserving its dependent result type?

This is the reading entry point. Start with the [ordinary model](../dCBPVminus/Challenge.lean),
then read [Specification.lean](Specification.lean) and
[ExistingModel.lean](ExistingModel.lean). Supporting proofs stay in `MinervaOrder`.
The [older inventory](../DcbpvPlus.lean) remains an appendix for additional
experiments and obligations, not the definition of success.

## Desired operation

Write `η : A → K` for pure return into the computation-index object. Let `Θ` be
a dependent tail over `K`, and let `P` be the underlying family of a computation
type over the extended context. Comprehension constructs the lifted map

```text
i : A.Θ[η] → K.Θ
```

Restriction along `i` takes a section over computations to its pure-return body.
The requested operation goes back:

```text
extend  : Section(P[i]) → Section(P)
restrict(extend(b)) = b
```

`DependentExtensionAt` formalizes this operation and unit equation independently
of FutureEvidence. `extension_exists_iff` identifies its local existence question
with surjectivity of restriction. The reverse implication uses classical choice;
it is not an executable synthesis procedure or a proof of uniform coherence.

The reusable contracts now belong to
`Minerva.Affect.SectionExtension`: `ExtensionAt`, `MotiveMapLaw`,
`SubstitutionLaw` for a specified square, and its cross-base form
`SubstitutionLawOver`. The old challenge-qualified names have been removed.
`OrdinaryLaw` remains in the specification and uses the actual monad
multiplication. These are equations to establish, not extra caller inputs.
An arbitrary square need not be an admissible source substitution square.
Generic substitution contracts close under identity and composition, including
the casts that transport their pure bodies. Composition still quantifies only
over bodies pulled from the original base.

This is a diagram-family formulation of the operation in Vákár's
[Definition 3](https://arxiv.org/html/1603.04298v1#S4), not yet a complete generic
`DcbpvPlus` model record. In particular, the file does not declare that every
value family is a computation type or that every family admits extension.

## Established restricted result

Fix the profile model, a tail `Θ`, its `NegativeTail` restriction, a computation
algebra `P`, and `PositiveFamily` transport `F`. The library constructs `extend`;
it does not assume an extension operation. The new adapter checks that it fills
the independent `DependentExtensionAt` type.

Its central theorem is stronger than the unit equation:

```text
{ s : Section(P) | Algebraic(F, s) } ≃ Body(P)
```

Restriction is the forward map; extension is its inverse. Thus every body has
an algebraic extension, unique among algebraic sections with that boundary.
The qualifier matters: it is not uniqueness among all sections.
`compatible_motive_map` fills the independent motive-map equation for the
existing signed maps. `compatible_tail_substitution` fills the independent
substitution equation for every admitted tail map `h : NegativeMap N M`.
Its square uses the actual singleton map and total tail map:

```text
unitLift Θ ≫ totalNatTrans h.map = onSingleton h ≫ unitLift Ψ
```

`tail_body` identifies the specification's transported body with the existing
construction's body. `compatible_tail_composition` checks the same contract
for a composite map with the family induced by two successive pullbacks.
These results reuse the established extension and its preservation laws.
`ordinary_agreement` fills `OrdinaryLaw` for the canonical empty tail and
constant free algebra. The adapter inserts the unit context, applies that same
signed extension, and removes the unit coordinates through an equivalence of
complete future profiles. The resulting map is the chosen monad's actual
`T.map k ≫ T.μ.app B` for every `k : A ⟶ T.obj B`.
`compatible_base_substitution` fills `SubstitutionLawOver` for every context
map `θ : D ⟶ E`. It uses the actual maps between the singleton and computation
contexts over `D.Elements` and `E.Elements`. `base_body` identifies the required
body comparison with the existing construction's pullback. The cross-base law
restricts existing bodies; it does not require every body on the new base to
descend from the old one. Its identity-base case is the original `SubstitutionLaw`.
`compatible_base_identity` and `compatible_base_composition` fill the independent
`ExtensionComparisonLaw` with the existing motive isomorphisms and tail maps.
The composition case compares bodies pulled from the original base, without
requiring all intermediate bodies to descend. Direct and successive motives
are compared explicitly; they are not declared definitionally equal.
`compatible_effectful_composition` fills `ExtensionPullbackLaw`: pulling back
an extended body along a Kleisli map remains in the image of the induced
extension. Restricting that section and extending it again returns the same
section. This law also closes under identity and composition generically.
These contracts do not assert that every section is selected by extension.

The construction takes signed restriction and transport with laws as inputs.
It constructs singleton indexing, evidence, extension, and the algebraicity
proof. Distinct signed choices can yield different extensions of the same body;
see `CertificateChoice.transport_data_can_change_extension` in the appendix.
Consequently, local existence alone cannot select a canonical model-wide operation.

## Constructor-driven formation

`Minerva.Affect.Formation` now constructs that signed data for a closed embedded
fragment. Tail codes admit constant diagrams, witness-indexed length assignments,
bounded selections over a preceding assignment, record-controlled lengths and
independent append. Structural substitutions admit
identity, composition, projections, pairing, constant natural maps and the
controlled-length projection. Selection constructors admit zero and full choices;
their projections preserve the original bound and selected assignment, with a
pointwise bound theorem. Value codes include actual witnesses and records
whose payload length depends on the retained witness. Computation codes admit
free algebras, coordinatewise products and structural pullback.

There is no constructor accepting an arbitrary `PositiveFamily`, transport or
extension certificate. Each computation code supplies the independent
`ExtensionAt` contract, an algebraic extension unique within its selected class,
and the substitution law. Identity and successive substitution use the actual
algebra reindexing comparisons. Product extension is coordinatewise, with no
claim to recover correlations of a free computation on joint values.

The examples preserve complete witness-dependent records through weakening and
context reordering. Stopped records retain distinct witnesses despite having
zero-length payloads. Selected records use the second field's assignment, and
an oversized selection is impossible. Elaboration rejects a record under the
wrong tail and a payload with the wrong witness-specific length.

This is a grammar of semantic formation codes, parameterized by value diagrams
and natural readouts. Appended fields can depend on the common behavior index,
but not on earlier appended fields. The selection constructor provides one
specific dependency between fields, not arbitrary dependent append.
Pairing may duplicate reusable logical data;
it is not an affine source rule. No parser, source-term calculus, arbitrary
dependent function former or native Rust correspondence is established here.

## What prevents a full dCBPV-plus claim?

1. **Admitted types and tails.** The closed grammar above supplies signed data
   uniformly for its constructors. The intended source language still needs its
   dependent-context and computation-type rules, an interpretation into that
   fragment or a justified extension of it, and coverage of its source substitutions.
2. **One coherent operation.** Assemble the checked ordinary, admitted tail-map,
   canonical base-change and effectful-composition laws with the chosen minus
   model's unit, comprehension and forgetful functor. The empty-tail,
   constant-free-algebra instance satisfies
   `OrdinaryLaw`; admitted tail maps satisfy `SubstitutionLaw`, including
   successive pullbacks; canonical changes of base satisfy `SubstitutionLawOver`.
   The base identity/composition comparisons and preservation under Kleisli
   pullback now have independent contracts too. These individual comparisons
   do not provide a full model-wide coherence package, identify every source
   substitution with an admitted semantic map, or settle strictification.
 shows that the finite fragment does not need strictification.
3. **Programs and execution.** A model result still needs source formation,
   interpretation, and correspondence with generated Rust for a language claim.
   Aeneas/Charon adapters remain separate. No concurrent progress, deadlock-freedom,
   runtime witness bound, or general source compiler theorem follows here.

History insertion and aggregate experiments in the appendix are not prerequisites
by definition. Their necessity must follow from a chosen source rule. Likewise,
ordinary bind returning a dependent pair remains useful without establishing plus.

## Verification and maintenance

From `proofs/`, run:

```sh
lake build DcbpvMinusChallenge DcbpvPlusChallenge
```

The plus target checks the specification, its restricted adapter, and the two
existing extension appendices. A successful build validates declarations and
proofs; it does not turn the remaining questions into proved existence claims.

Keep this directory about the target and its best established instance. Add a
new result here only if it resolves a listed gap or changes the central theorem.
Reusable implementation lemmas belong in the mathematical library. Before moving
supporting files into an archive, compute the retained entry points' dependency
closure; imported proofs remain active dependencies regardless of directory name.
