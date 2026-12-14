# Causal foundations and retained semantics

Start from the property you need. This library contains foundations for causal
concurrency, semantics used by implementation proofs, and research that has not
yet been separated. Membership alone is not a claim that a module is essential.

| Need | Mathematical starting points | Existing implementation contact |
| --- | --- | --- |
| Causal labels and independent prefixes | `CausalLabels`, `IndependentPrefixHistory` | Version-vector and HLC proofs |
| Finite support and resource accounting | `FiniteSupport`, `Amortization` | Pure/Span and Station proofs |
| Communication histories and their order | `CommunicationHistory`, `CommunicationOrder` | ExactHistory and EvidenceQuery |
| Schedule languages, canonical words, observation fences, and commitment | `FiberConnectivity`, `CanonicalWords`, `CanonicalWordsRepetition`, `LocalPersistence`, `FenceCompilation`, `FenceBridge`, `FenceExtraction`, `FencePosetCriterion` | CausalHistory audits |
| Enabled resource transitions and local concurrency | `PetriEnabling`, `PetriSteps`, `PetriConcurrency` | Petri and Influence |
| Occurrence histories, progress, and observation | `OccurrenceNet`, `SpineProgress`, `SpinePassage` | Retention and Kripke |
| Labelled transitions and ranked apartness | `Spine` | [`Issy.Bisimulation.Native`](../Issy/README.md#bisimulation-certificates) |
| Finite history representations and bounds | `HistoryTreeBytes`, `HistoryTreeWidth` | Titania |
| Dependent results and checked sequential execution | `FutureEvidenceAssignment`, `FutureEvidenceCurrentWitness`, `FutureEvidenceReturnRule` | Vav and DependentPayload |
| Certified discard of return witnesses | `FutureEvidenceDiscardChart`, `FutureEvidenceErasingEquation`, `FutureEvidenceSafeChart`, `FutureEvidenceCertifiedErasure`, `FutureEvidenceThinMonad`, `FutureEvidenceSafeCertificate`, `FutureEvidenceSafeDecision`, `FutureEvidenceSafeTable` | None; cited by the dCBPV challenge files |
| Subsingleton support and delayed evidence | `FutureEvidenceSubsingleton`, `FutureEvidenceDelayedBirth`, `FutureEvidenceDelayedUnit`, `FutureEvidenceBorrowControls`, `FutureEvidenceHistoryLift` | None yet |

Names in the middle column are modules under `MinervaOrder`. The last column
identifies consumers of these families, not a claim that every module has a
direct generated counterpart. Each theorem's hypotheses determine its scope;
local transition diamonds do not imply deadlock freedom or global confluence.

The scoped synchronous calculus now belongs to
[`Minerva.Process.Scoped`](../Minerva/Minerva/Process/README.md), including its
readiness classifier and examples. It is not re-exported by `MinervaOrder`.
The transition foundations it currently uses remain here under a checked,
four-module dependency boundary.

The [public reading map](../README.md) explains the curated `Minerva.Order`,
`Minerva.Affect`, and other semantic imports. The
[implementation guide](../MinervaExtract/README.md) explains source extraction
and correspondence. For the unresolved dependent-sequencing interface, use the
concise [challenges](../challenges/README.md).

## Research and reference material

Fifty modules exploring future-evidence representations, coefficient search,
and callable synthesis have moved to
[Minerva.Experiments](../Minerva/Minerva/Experiments/README.md). No retained
mathematical module or implementation proof imports that branch. Its proof
bodies, theorem names, and axiom checks are preserved, and its own default build
target keeps it checked. Shared ingredients with existing execution consumers
remain here.

The [scope reference](reference.md) preserves the boundaries cited by existing
design documents. The [module guide](MinervaOrder/mod.adoc) records ownership and
dependency rules. The former accumulated prose inventories were archived locally;
builds and maintained documentation do not depend on the untracked archive.

The next classification concerns the general dependent-extension and geometric
branches. Judge them by their mathematical role and actual consumers, including
shared dependencies. Originality, file names, and the existence of an umbrella
import are not criteria for promotion or removal.

## Checking

The authoritative package and pins live in `proofs/`. From that directory:

```sh
./verify-lean.sh MinervaOrder
./verify-lean.sh MinervaExperiments
./verify-lean.sh
```

The gate checks source dependencies and the axiom provider before building.
Foundations cannot import experiments or generated execution models. Research
can import foundations but cannot import generated models. Correspondence proofs
sit above both mathematics and extraction. No theorem transfers between those
layers without its explicit interpretation and assumptions.
