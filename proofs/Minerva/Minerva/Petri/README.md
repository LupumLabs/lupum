# Petri net composition

This subject owns composition and conservation laws for weighted token nets. It
is independent of process syntax, physical models and Rust extraction. `Synchronization`
defines additive composition after place maps and event selections have aligned
the contributing rows. Its initial marking is supplied separately by compatible
place bindings; shared initial values are identified, never summed.

The central enabling criterion is joint reservation: each participant's demand
fits its reserved portion and the portions together fit the source marking.
Individual enabledness is necessary but insufficient. A reserved joint step can
be serialized with the same final marking; the converse is false, since serial
production can fund a later consumption. This is a marking equation, not a
bisimulation between one charged/published event and two.

`Examples` checks both counterexamples. `MinervaPetri` builds every module,
including examples. The public `Minerva.Petri` root omits examples. The Rust
assembler in `minerva/src/metis/petri/assembly.rs` follows this rule after alignment;
these laws are not yet a source-correspondence proof of that assembler.

`Alignment` supplies the preceding place and event interpretation. An injective
place map extends each local row by zero outside its image; an event selects one
local action or no contribution. Eight guarded laws give exact mapped weights,
zero absent/outside contributions, local enabledness, and firing projection for
one aligned contribution. Three `AlignmentExamples` witnesses check a reordered
map with a private gap, an absent action needing no reservation, and a shared
place changing even though one component skips the event. Firing projection for
one contribution must not be applied to a synchronized net without accounting
for the other contributions at shared coordinates.

`Minerva.Verification.PetriAlignment` connects this row extension to the actual
generated `check_place_map` and `add_rows` definitions. The accepted check supplies
the embedding; successful accumulation produces the original rows plus the
extended contributions at every global coordinate, preserving row lengths.
Shape agreement and overflow bounds remain explicit premises. This closes the
alignment boundary for those kernels, not descriptor traversal, selection
validation, allocation, initial agreement, or the complete expression compiler.

`FiniteComposition` extends binary synchronization to a finite list of aligned
contributors. Multiplicity is retained: equal rows belonging to two participants
are counted twice. Eight guarded laws give the exact summed rows, the separately
agreed initial marking, append and permutation laws, component enabledness, a
joint reservation criterion, and preservation of coordinates untouched by every
participant. Its three examples distinguish repeated demand from a duplicated
initial marking, and show why a simultaneous output cannot fund a missing input.
Permutation is equality of admitted mathematical nets, not equality of Rust's
first-error order or of charged execution histories.

`Minerva.Verification.PetriEvent` records sequences of admitted, successful
generated `add_rows` calls with their actual intermediate buffers. Four guarded
laws construct a call from admission and overflow bounds, characterize each
return, sum a finite trace, and identify the net read from zero-initialized
buffers of the declared width. The initial marking is still supplied separately.
This is a proof interface for the production event loop: its descriptor traversal,
selection and slice-boundary correspondence must still construct such a trace.
No alternate Rust event compiler is introduced by the relational witness.

`Minerva.Verification.PetriEventAdmission` strengthens this interface to total
admission from a complete-event bound. `AdmittedRows` packages raw generated
slices, their successful source map check and its embedding. Six guarded laws
show that a successful trace exists exactly when the existing buffer values
plus every contribution fit independently in the input and output machine-word
rows. Nonnegative weights ensure every prefix also fits. The criterion is
invariant under permutation; zeroed buffers then yield the exact finite net.
Four source-model examples cover the inclusive maximum, input overflow, output
overflow and a nonzero accumulation base. This bounds construction storage;
execution still requires token availability and provider checks. The descriptor
loop must still produce the admitted operands in the declared selection order.

`Relaxation` owns P-semiflows and the continuous relaxation. The incidence
column of an action is the existing `effect` (post minus pre); there is no second
incidence carrier. A semiflow over a commutative ring annihilates each column.
Its weighted sum is constant along each `Runs` sequence. `RelaxedSolution` gives
a real marking that is continuous on `[t₀, t₁]`, with the right derivative
`∑ a, rate a t * effect N p a` for arbitrary real rates. A real semiflow is
constant along such a solution. `total_semiflow` gives the all-ones semiflow
when each action has equal total demand and production. Conservative transfer
between cells is this case. Rate formulae of a physical model stay with that
model.

A zero rate at an empty input does not keep the nonnegative orthant.
`RelaxedSolution.nonneg` needs nonnegative rates that stop while an input place
is negative. `RelaxationExamples.zero_consistency_insufficient` is a solution
whose rate stops only at an empty input; it leaves the orthant. Rates that are a
Lipschitz function of the marking are a known sufficient premise for the zero-only
condition; this subject does not prove that case. First-order rates `k a * n (source a)`, with one input
place per action, give the linear generator `firstOrder`. It is Metzler, and
`Metzler.exp_nonneg` shows that `exp (t • M)` keeps the orthant for `0 ≤ t`. The
exponential solves the relaxation and keeps each semiflow. Fifteen guarded laws
cover these claims. Three examples give the ring firing total, the ring
first-order flow and the refutation above.

## Dependency boundary

Modules may import this subject, Lean, Mathlib and exactly one temporary legacy
foundation: `MinervaOrder.PetriNet`. Its transitive dependencies are checked
against the same allowance. This reuses the canonical net carrier rather than
creating a duplicate. A later ownership migration must move that foundation and
update its clients; no import facade is introduced here.

The import audit rejects process syntax, other legacy semantic families,
experiments, extracted code and verification adapters in this subject. Process
interpretations belong in `Minerva.Integration`; Rust correspondence belongs in
`Minerva.Verification`. Pure net algebra is not a full bigraph model: place
forests, typed links, restriction and general contextual bisimulation remain
separate obligations. `Minerva.Integration.PetriBoundary` now supplies a specific
replacement theorem for an aligned event alphabet and a fixed shared boundary:
bisimulation of private states labelled by complete boundary demands and
productions survives composition with a net context that has its own private
places. It reuses this subject's additive synchronization. Its examples show
why isolated event bisimilarity is insufficient. It does not establish hiding,
physical/provider equivalence, or arbitrary descriptor correspondence.
`PetriBoundaryLayout` further identifies this composition with existing alignment
and finite accumulation under a bijective global layout. The source adapter
`Minerva.Verification.PetriBoundary` transfers the laws to actual admitted
generated row-call families, conditional on that layout and their semantic
contribution indices. Constructing these witnesses from the descriptor loop
remains open.

Run `./verify-lean.sh MinervaPetri` from `proofs/`. The guard inventory and public
theorem coverage are checked by `cargo test --test proof_hygiene`.
