import dCBPVminus.Challenge
import MinervaOrder.FutureEvidenceDerivationBase
import MinervaOrder.FutureEvidenceBaseLaws
import MinervaOrder.FutureEvidenceTransportChoice
import MinervaOrder.FutureEvidenceUnrestrictedAssociativity
import MinervaOrder.FutureEvidenceCertifiedErasure
import MinervaOrder.FutureEvidenceIdentity
import MinervaOrder.FutureEvidenceBranchSpan
import MinervaOrder.FutureEvidenceHistoryErasure
import Minerva.Affect.HistoryInsertion.Canonical
import MinervaOrder.FutureEvidenceAggregate
import MinervaOrder.FutureEvidenceAggregateAdjunction
import MinervaOrder.FutureEvidenceSequencingBridge
import MinervaOrder.FutureEvidenceTrajectory
import MinervaOrder.FutureEvidenceWorldRestriction
import MinervaOrder.FutureEvidenceCoreRestriction

/-!
# Supporting inventory: admitted dependent sequencing

Start with `dCBPVplus/README.md`, `Specification.lean`, and `ExistingModel.lean`.
They state the target independently and expose the existing restricted theorem.
This appendix retains the additional experiments and their original declarations.

EXTENSION SPECIFICATION. The ordinary model is established independently in
`dCBPVminus/Challenge.lean`. This file records proved extension machinery and
open requirements. A named goal is a proposition to prove, not a supplied proof.

From `proofs/`, run `lake build DcbpvPlusChallenge`. This checks the declarations below;
it does not establish the open goals or a source-language soundness theorem.
This specification is not a target of the ordinary-minus library build.

## The question

Which dependent result families and continuations admit sequencing over the
ordinary effect model, with formation rules that preserve admission under
substitution and nested composition?

The baseline already has its indexed free/forgetful adjunction, profile monad,
and ordinary Kleisli category. Ordinary effectful arrows have form `A ⟶ T B`.
The additional problem is dependence of the result on the value being returned.
The aggregate/display adjunction is useful additional structure for dependent
handlers; its existence does not by itself give this dependent sequencing rule.

## Reading order and boundaries

1. `baseline` reuses the established ordinary model without duplicating it.
2. The signed interfaces below state the compatibility data required by an
   admitted semantic extension. Their interpreter and coherence laws are proved.
3. Producing witnesses, searching for witnesses, and resolving algebraic
   evidence have different contracts. Their additional constructions are listed
   separately, including the canonical history-insertion construction.
4. Source formation, closure, and execution correspondence remain explicit
   acceptance requirements at the end.

A parallel schema, `challenges/DcbpvTopes.lean`, states the same layer from the
order: worlds, topes, and computation types as ordered diagrams with stable
suprema. The verified modules `FutureEvidenceTope` and `FutureEvidenceLaxFull`
carry its proved part. Neither file supersedes the other. This file tracks the
obligations; the schema records the preferred primitives.
-/

namespace MinervaChallenge.DcbpvPlus

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension

universe u

/-! ## 1. The established ordinary model -/

noncomputable abbrev baseline (C : Type u) [Category.{u} C] :
    DcbpvMinus (C ⥤ Type u) :=
  MinervaChallenge.DcbpvMinus.model C

#check baseline
#check MinervaChallenge.DcbpvMinus.Programs
#check MinervaChallenge.DcbpvMinus.kleisliAdjunction

variable {C : Type u} [Category.{u} C]

/-! ## 2. Restrictions on dependent sequencing

These are data-bearing interfaces with laws, not predicates inferred from an
ordinary full map:

* `NegativeTail` specifies restrictions of the dependent tail.
* `PositiveFamily` supplies the corresponding positive transport and its full
  action laws over complete profiles, including delayed evidence.
* `NegativeMap` and `PositiveMap` specify which maps preserve that structure.
* `Derivation` composes supplied semantic bodies and compatible maps. Its fold
  constructs an algebraic section. A source rule must construct these inputs;
  the certificate language alone is not a source admission algorithm.

Ordinary context substitution and signed argument substitution remain distinct.
Indices are actual dependent contexts, and distinct transport choices are data.
No observational quotient or blanket backward-transport rule is assumed.
-/

#check NegativeTail
#check PositiveFamily
#check NegativeMap
#check PositiveMap
#check AlgebraicSection.restrictEquiv
#check AlgebraicSection.extend_algebraic
#check AlgebraicSection.extend_map_of_algebraic
#check AlgebraicSection.extend_pullTail
#check AlgebraicSection.composition_of_algebraic
#check BaseSubstitution.extend_pull
#check BaseSubstitution.extend_identity
#check BaseSubstitution.extend_composition

/-! ### Established certificate laws: H1-H11

H1-H8 are discharged by the interpreter, its constructor equations, compatible
map coherence, and fixed-choice reconstruction. They reuse the established
extension/universal-property laws; they are not a second general recursion
principle. Equality of interpretations does not identify derivation trees.

H9, H11, and corrected H10 are discharged. Base change commutes with bodies and
motive maps directly; tail/program nodes require the shipped motive comparisons
and administrative nodes. The original shape-preservation equation is false.
H9a-H9c give identity/composition coherence on interpretations through those
comparisons. One composite base change and two successive base changes need
not produce the same tree. gives a scoped plan for canonical tree normalization and
shows that the finite consumer does not need it: the C2 and C3 certificates are in
`DependentCodeDcbpvMinusComposition`.
-/

#check Derivation.interpret
#check Derivation.interpret_body
#check Derivation.interpret_map
#check Derivation.interpret_tail
#check Derivation.interpret_program
#check Derivation.interpret_algebraic
#check Derivation.coherent_when_singletons_agree
#check Derivation.reconstruct_erasure
#check Derivation.interpret_eq_iff_erasure_eq
#check @PositiveMap.symmOfIso
#check @Derivation.baseChange
#check @Derivation.baseChange_shape
#check @Derivation.baseChange_shape_ne
#check @Derivation.interpret_baseChange
#check @Derivation.erase_baseChange
#check @Derivation.interpret_baseChange_identity
#check @Derivation.interpret_baseChange_composition

/-! ### Obstructions that delimit the extension

H12 is proved: two negative structures can share a singleton body but yield
unequal extensions. Kleisli pullback also differs from regenerating a chosen
restriction after a collapsing map. The next theorem retains those data.
-/

namespace CertificateChoice

abbrev World := Discrete PUnit
abbrev Values : World ⥤ Type := (Functor.const World).obj Bool
abbrev Tail : (FutureEvidence.diagram Values).Elements ⥤ Type :=
  CategoryOfElements.π (FutureEvidence.diagram Values) ⋙ (Functor.const World).obj Bool

theorem transport_data_can_change_extension :
    ∃ (negative₁ negative₂ : NegativeTail Tail)
      (result : Algebra (totalFunctor Tail).Elements)
      (positive₁ : PositiveFamily negative₁ result)
      (positive₂ : PositiveFamily negative₂ result)
      (body : Body result), extend positive₁ body ≠ extend positive₂ body :=
  TransportChoice.transport_data_can_change_extension

end CertificateChoice

/-!

The unrestricted witness-erasing associativity instance is refuted for
any nonempty world category when it agrees with ordinary bind on constant
results. The empty-world case is vacuous. This is an obstruction for this
profile semantics and these laws, not for every dependent effect language.
-/

#check UnrestrictedAssociativity.parenthesizations_differ
#check UnrestrictedAssociativity.discard_square_fails
#check UnrestrictedAssociativity.no_associative_extension
#check UnrestrictedAssociativity.associative_of_empty

/-! ### Certified witness erasure

Canonical discard of a return witness is a positive map on a negative tail
exactly when every profile with a tail value is safe. For exact return, safe is
thin: at most one value at every future arrow. A thin profile with a current
value is a return. So the thin profiles are the returns and the delayed thin
profiles, whose current component is empty.

Corrected hypothesis H1 prompt (not H1 of the certificate laws
above): the discard class is the thin profiles. The profiles whose return fibre
is inhabited at every future endpoint are the unit behaviors
(`return_future_iff_current`). That class is sufficient and not the largest
one. The empty profile and the delayed thin profiles are thin and are not unit
behaviors.

The safe chart is a subterminal negative tail. A tail admits positive discard
exactly when it maps to the safe chart. On the full chart the complete-profile
erasing equation holds exactly on thin profiles. The current-component
equation holds exactly when the current component is empty or the profile is a
return. AH is the associativity schema for a positive map `h` after a dependent
extension. On the safe chart its erasing instance, with `h = F(!)`, holds for
every body. The unrestricted refutation above is unchanged: the Boolean pair is
not thin.
-/

#check @DiscardChart.Safe
#check @DiscardChart.Thin
#check @DiscardChart.safe_id_iff_thin
#check @DiscardChart.thin_current_eq_pure
#check @DiscardChart.thin_iff_return_or_delayed
#check @DiscardChart.safe_iff_cosieve_eq
#check @DiscardChart.projection_eq_pure_iff_current
#check @DiscardChart.return_future_iff_current
#check @ErasingEquation.witnessExtension_nonempty_iff
#check @ErasingEquation.erasing_equation_iff
#check @ErasingEquation.current_equation_iff
#check @ErasingEquation.pair_equation_fails
#check @SafeChart.safeTail
#check @SafeChart.erase_positive_iff
#check @SafeChart.discard_positive_iff_valueErasure
#check @SafeChart.discard_positive_iff_toChart
#check @SafeChart.full_discard_not_positive
#check @SafeChart.retFamily
#check @SafeChart.freeToW2_map
#check @SafeChart.w2ToFree
#check @CertifiedErasure.erasing_law
#check @CertifiedErasure.erasing_at_safe
#check @CertifiedErasure.witness_erasing_of_thin
#check @CertifiedErasure.erasing_along_kernel

/-! ### The owned one-shot suspension

`Once(M;C)` is specified as `U_1(M & C)`: an owned one-shot shift of the
additive product of two commands over one environment. Its representing
property: owned maps from an environment `E` to `Once(M;C)` correspond to pairs
of commands over `E`, one with interface `M` and one with interface `C`. Force
selects the first command, and discard selects the second.

Additive eta must observe both eliminations and the lifecycle. The report
sketches eta modulo renaming and hiding of the wrapper cell. The sketch assumes
that weak bisimulation is observation-adequate and a congruence for the
eliminations, movement, and framing. Nothing here proves that premise, and the
sketch is not a proof. If allocation or a generation is observable, eta fails.

For the dependent form `U_1((Π_p (Q ⊸ M)) & C)`, discard stays outside the
dependent product. Beck-Chevalley is the invertibility of the canonical mate of
the comprehension square. In the indexed Day continuation model it is a theorem
(`Minerva.Affect.OwnedOnce.bcOnce`): the mate is invertible for every pure
substitution, non-injective ones included. That model is not the profile model.

Polarity: no third polarity is forced, and `Once` stays in the owned command
layer. By the next two statements, no full algebra has a carrier with an empty
fibre at a world. So a suspension carrier with an empty fibre carries no full
algebra. The report gives a full algebra on an alternative-run carrier
with one external owner. This file does not check it. The Day continuation
model of `Once` is `Minerva.Affect.OwnedOnce`, not this file.
-/

/-- Every full algebra has an inhabited fibre at every world: the action of the empty profile. -/
theorem algebra_fibre_nonempty (X : Algebra C) (c : C) : Nonempty (X.A.obj c) :=
  ⟨Algebra.bottom X c⟩

/-- The profile monad acts on no diagram with an empty fibre at a world. -/
theorem no_algebra_of_empty_fibre {Y : C ⥤ Type u} (c : C) (empty : IsEmpty (Y.obj c)) :
    ¬ ∃ X : Algebra C, X.A = Y := by
  rintro ⟨X, rfl⟩
  exact empty.false (Algebra.bottom X c)

/-! ## 3. Three operations with distinct contracts

P1, producing a witness. Retained-pair sequencing tags each returned witness
with its actual value before combining branches. It is typed for every family,
forms no `B[k/a]`, and inherits ordinary Kleisli associativity/monotonicity.
Safety is unconditional; coverage is equality exactly on inhabited branches.
-/

#check @Program.pairseq
#check @Program.pairseq_safe
#check @Program.pairseq_covering_iff
#check @Program.pairseq_mono
#check @pairseq_eq_star
#check @Program.star_assoc
#check @Program.star_mono

/-! P2, searching. An enumerable pure display has an exhaustive search, the
ordered Kleisli right adjoint of its pure program and the greatest safe lift.
Finite fibres, composition, and pure pullback are covered by the existing laws.
An apex witness in a span is not automatically an observation of its denotation:
reading it requires retention in the result or an invariance proof.
-/

#check @Enumeration.map_le_iff_le_lift
#check @Program.RightAdjoint.eq_search
#check @Enumeration.nonempty_iff_exists_rightAdjoint
#check @Enumeration.comp_search
#check @Enumeration.pullback_search
#check @Program.branch_factorization
#check @EnumerableSpan.den_eq_iff
#check @EnumerableSpan.den_comp

/-! P3, resolving. A dependent handler eliminates a family of full algebras.
The aggregate represents those handlers. An algebra element need not return a
tag: it can express a later obligation at a world with no current witness.
The full action law is stronger than preserving bottom and binary joins.
-/

#check @tag_pure
#check @tag_join
#check @tag_map
#check @DependentHandler
#check @DependentHandler.cut
#check @aggregateFree
#check @presentationEquiv
#check @presentSection_resolve
#check @presentSection_tag
#check @Aggregate.uniqueIso
#check @Aggregate.free
#check @Aggregate.ofCoequalizer
#check @Aggregate.seq_desc
#check @DependentHandler.seq_ofValueMap

section Aggregates

variable {A A' : C ⥤ Type u}

/-- A1, proved: same-universe aggregates exist for every full family. The
construction uses full coequalizers, with no underlying surjectivity assumption. -/
theorem aggregate_exists (P : Algebra A.Elements) : Nonempty (Aggregate P) :=
  ⟨Aggregate.canonical P⟩


#check @Aggregate.functor
#check @Aggregate.adjunction

/-- A2, proved: the unit detects the order within each fibre. -/
theorem aggregate_unit_embedding {P : Algebra A.Elements} (G : Aggregate P) (x : A.Elements)
    (p q : P.A.obj x) :
    AlgebraOrder.Le G.algebra (G.unit.j.app x.1 ⟨x.2, p⟩) (G.unit.j.app x.1 ⟨x.2, q⟩) ↔
      AlgebraOrder.Le P p q :=
  G.unit_le_iff x p q


/-- A3, proved: handlers reindex along every display map, preserving actual tags.
The induced aggregate comparison need not be invertible. -/
theorem dependentHandler_reindex (θ : A' ⟶ A) {P : Algebra A.Elements} {Q : Algebra C}
    (h : DependentHandler P Q) :
    ∃ h' : DependentHandler ((Algebra.reindex θ).obj P) Q,
      ∀ (c : C) (a : A'.obj c) (p : P.A.obj ⟨c, θ.app c a⟩),
        h'.j.app c ⟨a, p⟩ = h.j.app c ⟨θ.app c a, p⟩ :=
  ⟨h.reindex θ, fun _ _ _ => rfl⟩


#check @Aggregate.unit_injective
#check @DependentHandler.reindex_identity
#check @DependentHandler.reindex_composition
#check @Aggregate.reindexComparison
#check @Aggregate.reindexComparison_desc

end Aggregates

/-! ### History erasure and world change

P4, late tags. A naive pointwise dependent coproduct fails for a late-born tag.
The late-world construction uses thinness; terminality alone does not make the
left adjoint constant. P5, erasure. Witness transport, an invariant handler,
and a transparent family license different operations. The hereditary core is
the largest transparent subalgebra: it selects safe evidence rather than
converting arbitrary evidence. Global transparency can force the zero family.

A4 is established by `Minerva.Affect.HistoryInsertion.canonical`, using the
aggregate of the pulled-back algebra. Its full future-family detector gives
the exact designated filters on every aggregate element. The construction
requires no inhabited-history premise. `HistoryInsertionGoal` retains the
earlier inhabited statement and is discharged below from the stronger theorem.
-/

#check @AlgebraOrder.eq_bottom_of_subsingleton
#check @Aggregate.unit_eq_bottom_of_subsingleton
#check @LateWorld.homEquiv
#check @LateWorld.homEquivTwo
#check @LateWorld.ofOrderTop
#check @Cut.le_iff
#check @Cut.action
#check @Cut.action_profile
#check @Cut.hom
#check @Transparent.eq_bottom_of_constant
#check @free_transparent_iff
#check @LateWorld.aggregate_transparent
#check @Core.homEquiv
#check @Core.largest
#check @HistoryInsertion.ins_le_iff
#check @HistoryInsertion.ins_eq_iff
#check @HistoryInsertion.factors_iff
#check @HistoryInsertion.fold_injective_iff
#check @HistoryInsertion.invariant_fold
#check @LateWorld.twoTagInsertion
#check @LateWorld.twoTag_fold_not_injective

/-- A4's original inhabited formulation, retained as a compatibility statement. -/
def HistoryInsertionGoal : Prop :=
  ∀ (X : Algebra C) (H : C ⥤ Type u),
    (∀ c : C, Nonempty (H.obj c)) →
      ∃ G : Algebra C, Nonempty (HistoryInsertion X H G)

/-- The canonical aggregate proves A4; inhabitedness is needed only by selected erasure results. -/
theorem historyInsertionGoal : HistoryInsertionGoal (C := C) := by
  intro X H _inhabited
  exact Minerva.Affect.HistoryInsertion.exists_insertion H X

/-! A5 is proved under `UniqueFutureLift`: outgoing arrows, including their
 targets, lift uniquely. This gives cut compatibility and a natural core
 isomorphism. Open inclusions and context maps satisfy the condition. Necessity,
 more general world changes, and signed refinement remain separate questions.
-/

#check @WorldLift.restriction
#check @WorldLift.exact_iff_orderCompatible
#check @WorldLift.UniqueFutureLift.exact
#check @WorldLift.core_mem_restrict_iff
#check @WorldLift.coreRestrictionIso
#check @WorldLift.coreRestriction_natural
#check @Core.idempotent

/-! P6, composition of these operations. Searching then handling resolves
algebraic evidence; it does not return a witness automatically. Cuts commute
with handling, and resolution through the hereditary core gives fixed evidence.
These constructions are over world arrows. Signed refinement and the required
fibre-surjectivity clause for search are not supplied by this layer.
-/

#check @Enumeration.handle_lift
#check @Enumeration.handle_le_handle_lift
#check @Enumeration.handle_search_le_iff
#check @Program.cut_handle
#check @Program.mergeCut_handle_core
#check @aggregate_free_transparent_iff

/-! ## 4. Acceptance requirements for a language extension

The ordinary model is complete at its stated contract. H1-H9, H9a-H9c, H11,
corrected H10, H12, A1-A4, and conditional A5 are established. The remaining
work is not a missing ordinary adjunction.

* Formation and closure. Choose a small signed type-former signature and derive
  its negative/positive data and admitted maps from checked source constructors.
  Include the dependent result comparison needed by negative continuations.
  Prove ordinary substitution and nested composition preserve admission. The
  fixed-base displayed-return kernels are an existing test fragment; their
  closure does not yet settle changing-base source composition.
* Choice of erasure. State which witness transport, invariant observation, or
  transparent-family certificate a rule consumes. The unrestricted erasing
  associativity target remains excluded by the proved counterexample.
  Certified discard on the safe chart is the admitted erasing instance
  (`CertifiedErasure.erasing_law`).
* History and refinement. Use the canonical insertion when a rule requires its interface.
  Broader world/refinement interfaces need their own comparison laws; search
  needs the fibre-surjectivity condition, and cuts may compare only one way.
* Source and execution. The exact-return record rule already constructs a
  signed source leaf, and accepted/bounded substitution, reads, and the consumer
  have generated execution contacts. They are not general handler formation or
  whole-program future-profile adequacy. Follow `docs/dcbpv-source-and-execution.typ`
  for the exact subject, outcome, readiness, and native transfer boundaries.

Keep these semantic requirements independent of extracted carriers. Implementation
adapters import the mathematical library and generated Rust definitions, not
this challenge. In particular, semantic bottom remains distinct from refusal,
outer failure, divergence, and ownership dispositions. Current status and proof
priorities live in `docs/dcbpv-status.typ`; the geometric companion remains
`challenges/DcbpvTopes.lean`.
-/

end MinervaChallenge.DcbpvPlus

/-- info: 'MinervaChallenge.DcbpvPlus.baseline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.baseline

/-- info: 'MinervaChallenge.DcbpvPlus.HistoryInsertionGoal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.HistoryInsertionGoal

/-- info: 'MinervaChallenge.DcbpvPlus.historyInsertionGoal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.historyInsertionGoal

/-- info: 'MinervaChallenge.DcbpvPlus.algebra_fibre_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.algebra_fibre_nonempty

/-- info: 'MinervaChallenge.DcbpvPlus.no_algebra_of_empty_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.no_algebra_of_empty_fibre
