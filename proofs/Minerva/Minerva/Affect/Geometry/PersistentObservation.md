# Invariant Boolean observations

[`PersistentObservation.lean`](PersistentObservation.lean) admits a Boolean
readout as the existing natural-map type `Γ ⟶ const (ULift Bool)`. The `ULift`
only aligns universes. `ofEvaluation` requires the exact equation
`evaluate d (Γ.map f x) = evaluate c x` for every world arrow `f : c ⟶ d`.
The equation is the proof-bearing boundary; a Boolean result alone does not
supply it.

`phase o b` uses the existing contextual `Tope Γ.Elements` carrier. Both fibers
persist because the readout is invariant. `phase_opposite`, `phase_cover` and
`phase_disjoint` prove pointwise complementation, coverage and disjointness.
These are future cosieve masks. They do not describe causal past downsets.
A general upward-closed phase need not have a persistent pointwise complement;
intuitionistic negation quantifies over possible futures and need not coincide
with current absence.

`cut_eq` proves that a fiber's full-algebra cut is the identity at a context
element where the readout matches, and bottom otherwise. `cuts_join` specializes
the existing union-cut reconstruction law. `compatible` instantiates the existing
`Compatible.ofDisjoint` constructor, now owned by the public gluing module.
`partitionEquiv` gives an exact equivalence between a carrier and the pair of its
false-fixed and true-fixed parts. Its inverse is the existing compatible gluing
operation. This carrier equivalence makes no new claim about arbitrary
computation products or preservation of joint correlations.

Pure context substitution is composition of natural maps. Identity,
composition, phase pullback and full cut preservation are proved by
`substitute_id`, `substitute_comp`, `phase_substitute` and `cut_substitute`.
No injectivity premise is needed for substitution.

The predicates determine the readout: `phase_true_injective` has no nonbottom
premise. The operators have a different boundary. `cut_true_injective` requires
a nonbottom carrier element at every context element. `free_nonbottom` supplies
those witnesses for a free algebra when its value diagram is inhabited at every
element. The bottom-only subalgebra erases all distinctions between cuts.

[`PersistentObservationExamples.lean`](PersistentObservationExamples.lean)
builds separately from the public umbrella. Any Boolean function of retained
cube vertices gives a readout; coordinate faces are its axis instances, and a
compound predicate reconstructs full evidence. A false-to-true growing phase
has no persistent pointwise complement and cannot be an invariant readout.
Distinct constant readouts on the bottom-only subalgebra give identical cuts;
the inhabited free model gives faithful cuts.

The source lowering boundary remains separate. A future Aeneas/Charon adapter
would have to identify the generated readout with an `Observation` and prove
its exact transport law before obtaining these semantic cuts. It would also
need the relevant source correspondence and executable/runtime assumptions.
This module supplies neither an extraction adapter nor a dCBPV elaboration or
native execution theorem. Every declaration has a compiler-checked axiom guard;
the new proofs use only the existing `propext`, `Classical.choice`, and
`Quot.sound` foundation.
