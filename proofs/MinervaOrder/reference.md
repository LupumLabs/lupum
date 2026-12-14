# Referenced theorem boundaries

This short reference preserves scope notes cited by existing design documents.
Start with the [library map](README.md) for ordinary navigation. Exact hypotheses
and conclusions live in the linked Lean sources.

## Resource nets and monitored histories

[PetriRealization](MinervaOrder/PetriRealization.lean) proves resource/monitor
factorization from supplied realization evidence.
[OccurrenceNet](MinervaOrder/OccurrenceNet.lean) specializes it to reachable
selected histories, continuation lifting, and terminality. Distinct markings
can represent one observed history.

[SpineEvaluation](MinervaOrder/SpineEvaluation.lean) gives the separate bounded
silent-step contract. Silent steps preserve the decoded state and decrease a
bounded natural counter; a positive counter admits a silent step. At zero, every
source continuation lifts. Every visible step decodes to a source step, including
steps before zero. These assumptions exclude silent deadlock and divergence and
bound administrative work. They do not establish elapsed-time bounds or general
concurrent-step equivalence. `PetriEvaluation` and `OccurrenceEvaluation` provide
the corresponding adapters.

[PetriClauses](MinervaOrder/PetriClauses.lean) and
[PetriClauseRealization](MinervaOrder/PetriClauseRealization.lean) establish the
finite clause construction and its reachable count bounds. A native checker,
compiler, and generated execution correspondence remain separate obligations;
see the assurance plan (`docs/metis-net-bridge-assurance-plan.adoc`, archived).

## The Hoare dependent extension

[HoareExtension](MinervaOrder/HoareExtension.lean) proves finite singleton
aggregation and cover laws for the stated strictly covariant Hoare and
contravariant Smyth families. Result-changing dependent Kleisli composition
requires additional structure.

[VakarPowerset](MinervaOrder/VakarPowerset.lean) rules out an extension satisfying
its necessary Set-level law fragment for unrestricted powerset semantics over
`Fam(Set)`. [VakarFinite](MinervaOrder/VakarFinite.lean) gives the corresponding
finite-choice obstruction. These are obstructions for specified interfaces and
models, not nonexistence of all effectful dependent type theories. The
The source comparison (`docs/metis-vakar-powerset-obstruction.adoc`, archived) records the
connection to Vákár's laws.

[FiniteEvidence](MinervaOrder/FiniteEvidence.lean) retains each actual witness
in a dependent pair. Its projection keeps exactly the outcomes with inhabited
witness fibres; retaining every source outcome requires coverage. This positive
construction does not by itself supply the stronger extension principle.
[HoareStrictNaturality](MinervaOrder/HoareStrictNaturality.lean) separately checks
the strict-naturality obstruction; local extension laws do not imply full
substitution stability.

## Restricted finite evidence

[RestrictedEvidence](MinervaOrder/RestrictedEvidence.lean) uses natural
substitutions with predecessor lifting. They compose and survive ambient
pullback and dependent display extension, but this does not give a pullback
universal property among the restricted maps. Read-only weakening requires
surjective transport; contraction requires injective transport.

[RestrictedEvidenceAggregation](MinervaOrder/RestrictedEvidenceAggregation.lean)
proves finite predecessor propagation and the stated base-change laws.
[RestrictedEvidenceSequencing](MinervaOrder/RestrictedEvidenceSequencing.lean)
retains the first witness in the continuation and returned dependent pair;
its laws use the specified admissibility premises and canonical comparisons.
[RestrictedEvidenceResources](MinervaOrder/RestrictedEvidenceResources.lean)
distinguishes distinct outputs from raw witness occurrences. These classical
finite-set constructions and cardinality bounds do not provide executable
inverse search or runtime-cost guarantees. See the
the effect boundary (`docs/metis-dependent-effect-boundary.adoc`, archived).
