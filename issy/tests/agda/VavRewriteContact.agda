{-# OPTIONS --safe --cubical #-}

module VavRewriteContact where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
open import Vav.Target using (Term; lit; param; branch; fzero; fsuc; Env)
open import Vav.Boolean using (true; false)
open import VavRewriteSpec
import VavComparisonSpec as Vertical
import VavComparisonEquations as Equations
import VavComparisonTarget as Target
import VavComparisonAction as Action
import VavSquareCoherence as Square
import VavAlignedTransport as Transport
import VavHigherWitness as Higher
import VavObservedWitness as Observed
import VavSelectiveSquare as Selective
import VavActionParameters as Parameters
import VavSelectiveParameters as ParameterModel
import VavSelectiveCanonical as Canonical
import VavFramedMap as Framed
import VavFramedCounterexample as FramedCounterexample
import VavComparisonProduct as Product
import VavContextSubstitution as ContextSubstitution
import VavMixedActions as Mixed
import VavSelectiveMixed as MixedModel
import VavGenerated as Generated

private
  arity : {n : Nat} → Term n → Nat
  arity {n} term = n

  nested : Context (arity Generated.term)
  nested = compose-context (condition-context hole (lit true) (lit false))
    (yes-context (lit true) hole (lit false))

  diagonal : Substitution 1 (arity Generated.term)
  diagonal index = param fzero

  closed : Substitution 0 (arity Generated.term)
  closed index = lit false

retained : Comparison (true-route Generated.term) (same-route Generated.term)
retained = true-same Generated.term

paths-distinct : true-route Generated.term ≡ same-route Generated.term → Empty
paths-distinct = routes-distinct Generated.term

in-context : Comparison (under-sequence nested (true-route Generated.term))
  (under-sequence nested (same-route Generated.term))
in-context = context-comparison nested Generated.term

under-diagonal : Comparison (substitute-sequence diagonal (true-route Generated.term))
  (substitute-sequence diagonal (same-route Generated.term))
under-diagonal = substitution-comparison diagonal Generated.term

under-closed : Comparison (substitute-sequence closed (true-route Generated.term))
  (substitute-sequence closed (same-route Generated.term))
under-closed = substitution-comparison closed Generated.term

closed-paths-distinct : substitute-sequence closed (true-route Generated.term) ≡
  substitute-sequence closed (same-route Generated.term) → Empty
closed-paths-distinct = substitution-routes-distinct closed Generated.term

comparison-distinct : true-same Generated.term ≡
  paste (identity (true-route Generated.term)) (true-same Generated.term) → Empty
comparison-distinct = comparison-history-distinct Generated.term

comparison-erased : (inputs : Env (arity Generated.term)) →
  comparison-sound retained inputs ≡
  comparison-sound (paste (identity (true-route Generated.term)) retained) inputs
comparison-erased = comparison-history-erased Generated.term

normalized : Vertical.Chain (true-route Generated.term) (same-route Generated.term)
normalized = Vertical.normalize retained

normalized-roundtrip : Vertical.normalize (Vertical.decode normalized) ≡ normalized
normalized-roundtrip = Vertical.normalize-decode normalized

structural-history-normalized : normalized ≡
  Vertical.normalize (paste (identity (true-route Generated.term)) retained)
structural-history-normalized = Vertical.history-normalized Generated.term

context-label-retained : normalized ≡ Vertical.normalize (under hole retained) → Empty
context-label-retained = Vertical.action-label-retained Generated.term

normalized-diagonal : Vertical.Chain (substitute-sequence diagonal (true-route Generated.term))
  (substitute-sequence diagonal (same-route Generated.term))
normalized-diagonal = Vertical.substitute-chain diagonal normalized

normalized-closed : Vertical.Chain (substitute-sequence closed (true-route Generated.term))
  (substitute-sequence closed (same-route Generated.term))
normalized-closed = Vertical.substitute-chain closed normalized

interchange-still-distinct :
  Vertical.horizontal-left (Vertical.root (Vav.Target.branch (lit true) Generated.term Generated.term))
    (Vertical.root Generated.term) ≡
  Vertical.horizontal-right (Vertical.root (Vav.Target.branch (lit true) Generated.term Generated.term))
    (Vertical.root Generated.term) → Empty
interchange-still-distinct = Vertical.root-interchange-distinct Generated.term

history-equation : Equations.Equation retained (paste (identity (true-route Generated.term)) retained)
history-equation = Equations.symmetric (Equations.left-unit retained)

history-equation-complete : Equations.Equation retained (paste (identity (true-route Generated.term)) retained)
history-equation-complete = Equations.normal-complete _ _ structural-history-normalized

normalization-certified : Equations.Equation retained (Vertical.decode normalized)
normalization-certified = Equations.normalization-derivation retained

equation-under-diagonal : Equations.Equation (substituted diagonal retained)
  (substituted diagonal (paste (identity (true-route Generated.term)) retained))
equation-under-diagonal = Equations.substitution diagonal history-equation

equation-under-closed : Equations.Equation (substituted closed retained)
  (substituted closed (paste (identity (true-route Generated.term)) retained))
equation-under-closed = Equations.substitution closed history-equation

module NormalObservation = Equations.Descent
  {p = true-route Generated.term} {q = same-route Generated.term}
  Vertical.normalize Equations.normalize-respects

descended-normalization : (path : Vertical.Chain (true-route Generated.term) (same-route Generated.term)) →
  NormalObservation.descend path ≡ path
descended-normalization = Vertical.normalize-decode

equation-evidence-retained : Equations.reflexive {w = retained} ≡
  Equations.transitive Equations.reflexive Equations.reflexive → Empty
equation-evidence-retained = Equations.equation-history-distinct retained

context-label-not-related : Equations.Equation retained (under hole retained) → Empty
context-label-not-related = Equations.labels-not-related Generated.term

interchange-not-structural : Equations.Equation
  (Vertical.decode (Vertical.horizontal-left
    (Vertical.root (Vav.Target.branch (lit true) Generated.term Generated.term)) (Vertical.root Generated.term)))
  (Vertical.decode (Vertical.horizontal-right
    (Vertical.root (Vav.Target.branch (lit true) Generated.term Generated.term)) (Vertical.root Generated.term))) → Empty
interchange-not-structural = Equations.interchange-not-related
  (Vertical.root (Vav.Target.branch (lit true) Generated.term Generated.term)) (Vertical.root Generated.term)

module CountedInterchange = Target.Interchange Target.counting Target.counting-interchange

counted-interchange : Target.Interpret.raw Target.counting
  (Vertical.decode (Vertical.horizontal-left
    (Vertical.root (Vav.Target.branch (lit true) Generated.term Generated.term)) (Vertical.root Generated.term))) ≡
  Target.Interpret.raw Target.counting
  (Vertical.decode (Vertical.horizontal-right
    (Vertical.root (Vav.Target.branch (lit true) Generated.term Generated.term)) (Vertical.root Generated.term)))
counted-interchange = CountedInterchange.raw-commute
  (Vertical.root (Vav.Target.branch (lit true) Generated.term Generated.term)) (Vertical.root Generated.term)

retained-target-complete : Target.Interpret.raw Target.retained retained ≡
  Target.Interpret.raw Target.retained (paste (identity (true-route Generated.term)) retained) →
  Equations.Equation retained (paste (identity (true-route Generated.term)) retained)
retained-target-complete = Target.retained-reflects _ _

counted-context-label : Target.Interpret.raw Target.counting retained ≡
  Target.Interpret.raw Target.counting (under hole retained)
counted-context-label = Target.counting-loses-label Generated.term

private
  wrap : {n : Nat} → Term n → Term n
  wrap term = Vav.Target.branch (lit true) term term

  inner middle outer : Term (arity Generated.term)
  inner = wrap Generated.term
  middle = wrap inner
  outer = wrap middle

  left-atom : Vertical.Atom
    (append (same-route outer) (true-route middle))
    (append (same-route outer) (same-route middle))
  left-atom = Vertical.before-atom (same-route outer) (Vertical.root middle)

  right-atom : Vertical.Atom
    (append (true-route inner) (true-route Generated.term))
    (append (same-route inner) (true-route Generated.term))
  right-atom = Vertical.after-atom (Vertical.root inner) (true-route Generated.term)

  prefix-atom : Vertical.Atom
    (append (append (true-route outer) (true-route middle))
      (append (true-route inner) (true-route Generated.term)))
    (append (append (same-route outer) (true-route middle))
      (append (true-route inner) (true-route Generated.term)))
  prefix-atom = Vertical.after-atom
    (Vertical.after-atom (Vertical.root outer) (true-route middle))
    (append (true-route inner) (true-route Generated.term))

  suffix-atom : Vertical.Atom
    (append (append (same-route outer) (same-route middle))
      (append (same-route inner) (true-route Generated.term)))
    (append (append (same-route outer) (same-route middle))
      (append (same-route inner) (same-route Generated.term)))
  suffix-atom = Vertical.before-atom (append (same-route outer) (same-route middle))
    (Vertical.before-atom (same-route inner) (Vertical.root Generated.term))

counted-nonempty-context : Target.Interpret.run Target.counting
  (Vertical.join (Vertical.single prefix-atom)
    (Vertical.join (Vertical.horizontal-left left-atom right-atom) (Vertical.single suffix-atom))) ≡
  Target.Interpret.run Target.counting
  (Vertical.join (Vertical.single prefix-atom)
    (Vertical.join (Vertical.horizontal-right left-atom right-atom) (Vertical.single suffix-atom)))
counted-nonempty-context = CountedInterchange.contextual-commute left-atom right-atom
  (Vertical.single prefix-atom) (Vertical.single suffix-atom)

module ActionContact (target : Target.Target) (actions : Action.Actions target) where
  module E = Action.Equivariance target actions
  open Target.Interpret target
  open Action.VerticalMap using (map)
  open Action.Lift using (action)

  diagonal-action : map (action (Action.Actions.substitution actions diagonal)) (raw retained) ≡
    raw (substituted diagonal retained)
  diagonal-action = E.raw-substitution diagonal retained

  closed-action : map (action (Action.Actions.substitution actions closed)) (raw retained) ≡
    raw (substituted closed retained)
  closed-action = E.raw-substitution closed retained

  nested-action : map (action (Action.Actions.context actions nested)) (raw retained) ≡ raw (under nested retained)
  nested-action = E.raw-context nested retained

  prefix-action : map (action (Action.Actions.prefix actions (true-route (wrap Generated.term)))) (raw retained) ≡
    raw (before (true-route (wrap Generated.term)) retained)
  prefix-action = E.raw-prefix (true-route (wrap Generated.term)) retained

  suffix-action : map (action (Action.Actions.suffix actions (true-route Generated.term)))
    (raw (true-same (wrap Generated.term))) ≡ raw (after (true-same (wrap Generated.term)) (true-route Generated.term))
  suffix-action = E.raw-suffix (true-route Generated.term) (true-same (wrap Generated.term))

module RetainedActionContact = ActionContact Target.retained Action.retained-actions
module CountingActionContact = ActionContact Target.counting Action.counting-actions
module MappedInterchange = Action.TransportedInterchange Target.counting Action.counting-actions Target.counting-interchange

mapped-interchange-diagonal : Target.Interpret.run Target.counting
  (Vertical.substitute-chain diagonal (Vertical.horizontal-left left-atom right-atom)) ≡
  Target.Interpret.run Target.counting
  (Vertical.substitute-chain diagonal (Vertical.horizontal-right left-atom right-atom))
mapped-interchange-diagonal = MappedInterchange.substitution diagonal left-atom right-atom

mapped-interchange-context : Target.Interpret.run Target.counting
  (Vertical.under-chain nested (Vertical.horizontal-left left-atom right-atom)) ≡
  Target.Interpret.run Target.counting
  (Vertical.under-chain nested (Vertical.horizontal-right left-atom right-atom))
mapped-interchange-context = MappedInterchange.context nested left-atom right-atom

empty-context-retained : Action.VerticalMap.map (Action.Lift.action (Action.Actions.context Action.retained-actions hole))
  (Target.Interpret.raw Target.retained retained) ≡ Target.Interpret.raw Target.retained retained → Empty
empty-context-retained = Action.retained-hole-nonidentity Generated.term

module ComposedRetained = Action.Lifted
  (Action.compose-lift (Action.Actions.context Action.retained-actions nested {a = wrap Generated.term} {b = Generated.term})
    (Action.Actions.substitution Action.retained-actions diagonal))

composed-action : Action.VerticalMap.map
  (Action.Lift.action (Action.compose-lift (Action.Actions.context Action.retained-actions nested {a = wrap Generated.term} {b = Generated.term})
    (Action.Actions.substitution Action.retained-actions diagonal)))
  (Target.Interpret.run Target.retained normalized) ≡
  Target.Interpret.run Target.retained
    (Vertical.substitute-chain diagonal (Vertical.under-chain nested normalized))
composed-action = ComposedRetained.equivariant normalized

mapped-interchange-prefix : Target.Interpret.run Target.counting
  (Vertical.before-chain (true-route (wrap outer)) (Vertical.horizontal-left left-atom right-atom)) ≡
  Target.Interpret.run Target.counting
  (Vertical.before-chain (true-route (wrap outer)) (Vertical.horizontal-right left-atom right-atom))
mapped-interchange-prefix = MappedInterchange.prefix (true-route (wrap outer)) left-atom right-atom

mapped-interchange-suffix : Target.Interpret.run Target.counting
  (Vertical.after-chain (true-route Generated.term)
    (Vertical.horizontal-left (Vertical.root middle) (Vertical.root inner))) ≡
  Target.Interpret.run Target.counting
  (Vertical.after-chain (true-route Generated.term)
    (Vertical.horizontal-right (Vertical.root middle) (Vertical.root inner)))
mapped-interchange-suffix = MappedInterchange.suffix (true-route Generated.term)
  (Vertical.root middle) (Vertical.root inner)

coherent-square-diagonal : Square.Aligned.Coherent
  (Square.Alignments.substitution Square.counting-alignments diagonal left-atom right-atom)
  (MappedInterchange.substitution diagonal left-atom right-atom)
  (Target.AtomicInterchange.commute Target.counting-interchange
    (Vertical.substituted-atom diagonal left-atom) (Vertical.substituted-atom diagonal right-atom))
coherent-square-diagonal = Square.Coherence.substitution Square.counting-coherence diagonal left-atom right-atom

coherent-square-closed : Square.Aligned.Coherent
  (Square.Alignments.substitution Square.counting-alignments closed left-atom right-atom)
  (MappedInterchange.substitution closed left-atom right-atom)
  (Target.AtomicInterchange.commute Target.counting-interchange
    (Vertical.substituted-atom closed left-atom) (Vertical.substituted-atom closed right-atom))
coherent-square-closed = Square.Coherence.substitution Square.counting-coherence closed left-atom right-atom

coherent-square-context : Square.Aligned.Coherent
  (Square.Alignments.context Square.counting-alignments nested left-atom right-atom)
  (MappedInterchange.context nested left-atom right-atom)
  (Target.AtomicInterchange.commute Target.counting-interchange
    (Vertical.under-atom nested left-atom) (Vertical.under-atom nested right-atom))
coherent-square-context = Square.Coherence.context Square.counting-coherence nested left-atom right-atom

coherent-square-prefix : Square.Aligned.Coherent
  (Square.Alignments.prefix Square.counting-alignments (true-route (wrap outer)) left-atom right-atom)
  (MappedInterchange.prefix (true-route (wrap outer)) left-atom right-atom)
  (Target.AtomicInterchange.commute Target.counting-interchange
    (Vertical.before-atom (true-route (wrap outer)) left-atom) right-atom)
coherent-square-prefix = Square.Coherence.prefix Square.counting-coherence
  (true-route (wrap outer)) left-atom right-atom

coherent-square-suffix : Square.Aligned.Coherent
  (Square.Alignments.suffix Square.counting-alignments (true-route Generated.term)
    (Vertical.root middle) (Vertical.root inner))
  (MappedInterchange.suffix (true-route Generated.term) (Vertical.root middle) (Vertical.root inner))
  (Target.AtomicInterchange.commute Target.counting-interchange
    (Vertical.root middle) (Vertical.after-atom (Vertical.root inner) (true-route Generated.term)))
coherent-square-suffix = Square.Coherence.suffix Square.counting-coherence
  (true-route Generated.term) (Vertical.root middle) (Vertical.root inner)

coherent-square-identity : Square.Aligned.Coherent (Transport.identity-alignment _ _)
  (MappedInterchange.substitution diagonal left-atom right-atom)
  (MappedInterchange.substitution diagonal left-atom right-atom)
coherent-square-identity = Transport.identity-path
  (MappedInterchange.substitution diagonal left-atom right-atom)

coherent-square-composite : Square.Aligned.Coherent
  (Transport.compose-alignment
    (Square.Alignments.substitution Square.counting-alignments diagonal left-atom right-atom)
    (Transport.identity-alignment _ _))
  (MappedInterchange.substitution diagonal left-atom right-atom)
  (Target.AtomicInterchange.commute Target.counting-interchange
    (Vertical.substituted-atom diagonal left-atom) (Vertical.substituted-atom diagonal right-atom))
coherent-square-composite = Transport.compose-coherence
  (Square.Alignments.substitution Square.counting-alignments diagonal left-atom right-atom)
  (Transport.identity-alignment _ _)
  {w = MappedInterchange.substitution diagonal left-atom right-atom}
  {chosen = Target.AtomicInterchange.commute Target.counting-interchange
    (Vertical.substituted-atom diagonal left-atom) (Vertical.substituted-atom diagonal right-atom)}
  {final = Target.AtomicInterchange.commute Target.counting-interchange
    (Vertical.substituted-atom diagonal left-atom) (Vertical.substituted-atom diagonal right-atom)}
  coherent-square-diagonal (Transport.identity-path _)

module HigherSource = Higher.IdentitySubstitution Generated.term

higher-plain-square : Square.Aligned.Coherent
  (Square.Alignments.substitution Higher.alignments param HigherSource.left-atom HigherSource.right-atom)
  (Action.TransportedInterchange.substitution Higher.target Higher.actions Higher.plain
    param HigherSource.left-atom HigherSource.right-atom)
  (Target.AtomicInterchange.commute Higher.plain
    (Vertical.substituted-atom param HigherSource.left-atom) (Vertical.substituted-atom param HigherSource.right-atom))
higher-plain-square = Square.Coherence.substitution Higher.plain-coherent
  param HigherSource.left-atom HigherSource.right-atom

higher-winding-square : Square.Aligned.Coherent
  (Square.Alignments.substitution Higher.alignments param HigherSource.left-atom HigherSource.right-atom)
  (Action.TransportedInterchange.substitution Higher.target Higher.actions Higher.winding
    param HigherSource.left-atom HigherSource.right-atom)
  (Target.AtomicInterchange.commute Higher.winding
    (Vertical.substituted-atom param HigherSource.left-atom) (Vertical.substituted-atom param HigherSource.right-atom))
higher-winding-square = Square.Coherence.substitution Higher.winding-coherent
  param HigherSource.left-atom HigherSource.right-atom

higher-twisted-obstruction : HigherSource.SelectedCoherence → Empty
higher-twisted-obstruction = HigherSource.obstruction

module ObservedSource = Observed.AtTerm Generated.term

observed-chain : Target.Interpret.raw Observed.Observed.target retained Product.left ≡ normalized
observed-chain = Observed.observation retained

observed-labels : ObservedSource.value ≡
  Target.Interpret.raw Observed.Observed.target (under hole retained) → Empty
observed-labels = ObservedSource.labels-distinct

observed-loop : ObservedSource.loop ≡ (λ _ → ObservedSource.value) → Empty
observed-loop = ObservedSource.loop-distinct

observed-closed : Action.VerticalMap.map
  (Action.Lift.action (Action.Actions.substitution Observed.observed-actions closed))
  (Target.Interpret.raw Observed.Observed.target retained) Product.left ≡
  Target.Interpret.raw Target.retained (substituted closed retained)
observed-closed = Observed.ObservedAction.substitution closed retained Product.left

counted-winding-square : Square.Aligned.Coherent
  (Square.Alignments.substitution Observed.counted-alignments diagonal left-atom right-atom)
  (Action.TransportedInterchange.substitution Observed.Counted.target Observed.counted-actions Observed.winding
    diagonal left-atom right-atom)
  (Target.AtomicInterchange.commute Observed.winding
    (Vertical.substituted-atom diagonal left-atom) (Vertical.substituted-atom diagonal right-atom))
counted-winding-square = Square.Coherence.substitution Observed.winding-coherent diagonal left-atom right-atom

module SelectiveSource = Selective.AtTerm Generated.term
module SelectiveMixed = Selective.MixedKinds Generated.term
module Selected = Selective.Selected Selective.winding-choice

selective-square : Target.AtomicSquare Selective.Combined.target HigherSource.left-atom HigherSource.right-atom
selective-square = SelectiveSource.selected Selective.winding-choice

selective-diagonal : Square.LocalCoherence.substitution Selective.Combined.target Selective.combined-actions
  diagonal HigherSource.left-atom HigherSource.right-atom
  (Square.Alignments.substitution Selective.combined-alignments diagonal HigherSource.left-atom HigherSource.right-atom)
  selective-square
  (Selective.choose Higher.winding (Vertical.substituted-atom diagonal HigherSource.left-atom)
    (Vertical.substituted-atom diagonal HigherSource.right-atom) (λ _ → Selective.root-kind))
selective-diagonal = Selected.substitution diagonal HigherSource.left-atom HigherSource.right-atom (λ _ → Selective.root-kind)

selective-mixed-obstruction : Target.AtomicSquare Selective.Combined.target SelectiveMixed.first SelectiveMixed.second → Empty
selective-mixed-obstruction = SelectiveMixed.no-square

selective-choices-distinct : SelectiveSource.selected Selective.winding-choice ≡
  SelectiveSource.selected Selective.plain-choice → Empty
selective-choices-distinct = SelectiveSource.choices-distinct

selective-twisted-obstruction : SelectiveSource.TwistedCoherence → Empty
selective-twisted-obstruction = SelectiveSource.twisted-obstruction

module ParameterSource = ParameterModel.Selected Selective.winding-choice
  HigherSource.left-atom HigherSource.right-atom (λ _ → Selective.root-kind)

parameter-laws : Parameters.Laws Selective.Combined.target Selective.combined-actions
parameter-laws = ParameterModel.laws

parameter-substitution : (σ : Substitution 0 1) →
  Square.Aligned.path (Parameters.MapAgreement.alignment
    (Parameters.Laws.substitution-composition parameter-laws σ diagonal ParameterSource.B) _ _) selective-square ≡
  (λ i → ParameterModel.SelectedAction.substitution (λ x → substitute σ (diagonal x)) ParameterSource.B (selective-square i))
parameter-substitution σ = ParameterSource.substitution-composition σ diagonal

parameter-context : Square.Aligned.path (Parameters.MapAgreement.alignment
  (Parameters.Laws.context-composition parameter-laws nested nested ParameterSource.B) _ _) selective-square ≡
  (λ i → ParameterModel.SelectedAction.context (compose-context nested nested) ParameterSource.B (selective-square i))
parameter-context = ParameterSource.context-composition nested nested

parameter-retained-obstruction : Parameters.Laws Target.retained Action.retained-actions → Empty
parameter-retained-obstruction = ParameterModel.no-retained-laws

parameter-substitution-identity : Square.Aligned.path (Parameters.MapAgreement.alignment
  (Parameters.Laws.substitution-identity parameter-laws ParameterSource.B) _ _) selective-square ≡ selective-square
parameter-substitution-identity = ParameterSource.substitution-identity

parameter-context-identity : Square.Aligned.path (Parameters.MapAgreement.alignment
  (Parameters.Laws.context-identity parameter-laws ParameterSource.B) _ _) selective-square ≡ selective-square
parameter-context-identity = ParameterSource.context-identity

parameter-prefix-identity : Square.Aligned.path (Parameters.MapAgreement.alignment
  (Parameters.Laws.prefix-identity parameter-laws ParameterSource.B) _ _) selective-square ≡ selective-square
parameter-prefix-identity = ParameterSource.prefix-identity

parameter-suffix-identity : Square.Aligned.path (Parameters.MapAgreement.alignment
  (Parameters.Laws.suffix-identity parameter-laws ParameterSource.B) _ _) selective-square ≡ selective-square
parameter-suffix-identity = ParameterSource.suffix-identity

private
  intermediate : Term (arity Generated.term)
  intermediate = branch (lit true) Generated.term Generated.term

  reducible : Term (arity Generated.term)
  reducible = branch (lit true) intermediate intermediate

module WhiskeredAtoms = Higher.IdentitySubstitution reducible
module Whiskered = ParameterModel.Selected Selective.winding-choice
  WhiskeredAtoms.left-atom WhiskeredAtoms.right-atom (λ _ → Selective.root-kind)

private
  start : Term (arity Generated.term)
  start = Parameters.Boundary.source Whiskered.B

  prefix-inner : Sequence (branch (lit true) start start) start
  prefix-inner = true-route start

  prefix-outer : Sequence (branch (lit true) (branch (lit true) start start) (branch (lit true) start start))
    (branch (lit true) start start)
  prefix-outer = true-route (branch (lit true) start start)

parameter-prefix : Square.Aligned.path (Parameters.MapAgreement.alignment
  (Parameters.Laws.prefix-composition parameter-laws Whiskered.B prefix-outer prefix-inner) _ _) Whiskered.square ≡
  (λ i → ParameterModel.SelectedAction.prefix Whiskered.B (append prefix-outer prefix-inner) (Whiskered.square i))
parameter-prefix = Whiskered.prefix-composition prefix-outer prefix-inner

parameter-suffix : Square.Aligned.path (Parameters.MapAgreement.alignment
  (Parameters.Laws.suffix-composition parameter-laws Whiskered.B (true-route intermediate) (true-route Generated.term)) _ _)
  Whiskered.square ≡
  (λ i → ParameterModel.SelectedAction.suffix Whiskered.B
    (append (true-route intermediate) (true-route Generated.term)) (Whiskered.square i))
parameter-suffix = Whiskered.suffix-composition (true-route intermediate) (true-route Generated.term)


module CanonicalSource = Canonical.At HigherSource.left-atom HigherSource.right-atom
module CanonicalLaws = Canonical.Laws HigherSource.left-atom HigherSource.right-atom

canonical-substitution-identity : CanonicalSource.Substitution.canonical param selective-square ≡
  CanonicalSource.encode-witness selective-square
canonical-substitution-identity = CanonicalLaws.substitution-identity selective-square

canonical-context-identity : CanonicalSource.Under.canonical hole selective-square ≡
  CanonicalSource.encode-witness selective-square
canonical-context-identity = CanonicalLaws.context-identity selective-square

canonical-prefix-identity : CanonicalSource.Prefix.canonical done selective-square ≡
  CanonicalSource.encode-witness selective-square
canonical-prefix-identity = CanonicalLaws.prefix-identity selective-square

canonical-suffix-identity : CanonicalSource.Suffix.canonical done selective-square ≡
  CanonicalSource.encode-witness selective-square
canonical-suffix-identity = CanonicalLaws.suffix-identity selective-square

module CanonicalSubstitution (σ : Substitution 0 1) where
  module Law = CanonicalLaws.Substitution diagonal σ
  composition : Law.Second.canonical (Framed.Map.apply Law.First.Actual.map selective-square) ≡
    Law.Combined.canonical selective-square
  composition = Law.composition selective-square

module CanonicalContext = CanonicalLaws.Under nested nested
canonical-context : CanonicalContext.Second.canonical
  (Framed.Map.apply CanonicalContext.First.Actual.map selective-square) ≡
  CanonicalContext.Combined.canonical selective-square
canonical-context = CanonicalContext.composition selective-square

module CanonicalWhiskered = Canonical.Laws WhiskeredAtoms.left-atom WhiskeredAtoms.right-atom
module CanonicalPrefix = CanonicalWhiskered.Prefix prefix-inner prefix-outer
module CanonicalSuffix = CanonicalWhiskered.Suffix (true-route intermediate) (true-route Generated.term)

canonical-prefix : CanonicalPrefix.Second.canonical
  (Framed.Map.apply CanonicalPrefix.First.Actual.map Whiskered.square) ≡
  CanonicalPrefix.Combined.canonical Whiskered.square
canonical-prefix = CanonicalPrefix.composition Whiskered.square

canonical-suffix : CanonicalSuffix.Second.canonical
  (Framed.Map.apply CanonicalSuffix.First.Actual.map Whiskered.square) ≡
  CanonicalSuffix.Combined.canonical Whiskered.square
canonical-suffix = CanonicalSuffix.composition Whiskered.square

canonical-choices-distinct : CanonicalSource.encode-witness (SelectiveSource.selected Selective.winding-choice) ≡
  CanonicalSource.encode-witness (SelectiveSource.selected Selective.plain-choice) → Empty
canonical-choices-distinct equal = SelectiveSource.choices-distinct
  (CanonicalSource.reflect-witness _ _ equal)

canonical-endpoint-obstruction : Framed.Compatible FramedCounterexample.winding
  (Framed.identity FramedCounterexample.circle) FramedCounterexample.same-map → Empty
canonical-endpoint-obstruction = FramedCounterexample.no-compatible


private
  mixed-inner : Context 1
  mixed-inner = condition-context
    (yes-context (param fzero) (no-context (param fzero) (lit false) hole) (param fzero))
    (param fzero) (lit true)

  mixed-outer : Context 2
  mixed-outer = no-context (param (fsuc fzero)) (param fzero) hole

  expanded : Substitution 2 1
  expanded index = branch (param fzero) (param (fsuc fzero)) (lit false)

  contracted : Substitution 1 2
  contracted index = branch (param fzero) (lit true) (lit false)

  mixed-term = substitute diagonal Generated.term
  mixed-route = substitute-sequence diagonal (true-route Generated.term)

mixed-step : PathP (λ i → Step
  (ContextSubstitution.substitute-plug expanded mixed-inner (branch (lit true) mixed-term mixed-term) i)
  (ContextSubstitution.substitute-plug expanded mixed-inner mixed-term i))
  (substitute-step expanded (under-step mixed-inner (select-true mixed-term mixed-term)))
  (under-step (ContextSubstitution.substitute-context expanded mixed-inner)
    (substitute-step expanded (select-true mixed-term mixed-term)))
mixed-step = ContextSubstitution.substitute-under-step expanded mixed-inner (select-true mixed-term mixed-term)

mixed-sequence : PathP (λ i → Sequence
  (ContextSubstitution.substitute-plug expanded mixed-inner (branch (lit true) mixed-term mixed-term) i)
  (ContextSubstitution.substitute-plug expanded mixed-inner mixed-term i))
  (substitute-sequence expanded (under-sequence mixed-inner mixed-route))
  (under-sequence (ContextSubstitution.substitute-context expanded mixed-inner) (substitute-sequence expanded mixed-route))
mixed-sequence = ContextSubstitution.substitute-under-sequence expanded mixed-inner mixed-route

mixed-context-distribution : ContextSubstitution.substitute-context expanded (compose-context mixed-inner mixed-inner) ≡
  compose-context (ContextSubstitution.substitute-context expanded mixed-inner)
    (ContextSubstitution.substitute-context expanded mixed-inner)
mixed-context-distribution = ContextSubstitution.substitute-compose-context expanded mixed-inner mixed-inner

mixed-context-identity : ContextSubstitution.substitute-context param mixed-inner ≡ mixed-inner
mixed-context-identity = ContextSubstitution.substitute-context-id mixed-inner

mixed-context-composition :
  ContextSubstitution.substitute-context contracted (ContextSubstitution.substitute-context expanded mixed-inner) ≡
  ContextSubstitution.substitute-context (λ index → substitute contracted (expanded index)) mixed-inner
mixed-context-composition = ContextSubstitution.substitute-context-compose contracted expanded mixed-inner

module MixedSource = MixedModel.Selected Selective.winding-choice
  HigherSource.left-atom HigherSource.right-atom (λ _ → Selective.root-kind)
module MixedComposition = MixedSource.Composition mixed-outer expanded mixed-inner diagonal

mixed-composition : Square.Aligned.path (Parameters.MapAgreement.alignment MixedComposition.Law.composition _ _)
  MixedSource.square ≡ (λ i → MixedComposition.Law.combined (MixedSource.square i))
mixed-composition = MixedComposition.witness

mixed-identity : Square.Aligned.path (Parameters.MapAgreement.alignment
  (MixedModel.Insertion.insertion-identity MixedSource.B) _ _) MixedSource.square ≡ MixedSource.square
mixed-identity = MixedSource.insertion-identity

module MixedDiagonal = MixedModel.Selected Selective.winding-choice
  (Vertical.substituted-atom diagonal HigherSource.left-atom)
  (Vertical.substituted-atom diagonal HigherSource.right-atom) (λ _ → Selective.root-kind)

mixed-action : Square.Aligned.path (Parameters.MapAgreement.alignment
  (Mixed.MixedLaws.substitution-context MixedModel.mixed expanded mixed-inner MixedDiagonal.B) _ _) MixedDiagonal.square ≡
  (λ i → MixedDiagonal.A.context (ContextSubstitution.substitute-context expanded mixed-inner)
    (Parameters.substitution-boundary expanded MixedDiagonal.B)
    (MixedDiagonal.A.substitution expanded MixedDiagonal.B (MixedDiagonal.square i)))
mixed-action = MixedDiagonal.mixed-witness expanded mixed-inner

mixed-retained-obstruction : Mixed.MixedLaws Target.retained Action.retained-actions → Empty
mixed-retained-obstruction = MixedModel.no-retained-mixed
