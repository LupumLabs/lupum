# Intuitionistic semantics

This subject owns abstract formulas, Kripke forcing, typed finite programs, and
resource-sensitive observation. It depends on mathematical order and transition
foundations. Extracted carriers and native correspondence belong in
`Minerva.Verification`.

The finite-future foundation separates logical exactness from particular policies:

- `FiniteFuture` proves that theory inclusion is realized by a future with the
  same full theory when the source cone is finite. Atomic agreement and rooted
  future lifting suffice for forcing exactness without finiteness. For an
  already monotone classifier, finite source cones and a logically reduced target
  make those conditions necessary.
- `TheoryReduction` takes the actual range of full theories, ordered by inclusion,
  as the canonical target. Under finite source cones, it is reduced and exact.
  A finite exact observer exists exactly when the theory range is finite; the
  canonical cardinality is no larger than any finite exact target. This is a
  mathematical specification, with no executable full-theory oracle.
- `RootExtension` adds a root over a future-closed old set while preserving old
  forcing. Atomic agreement and equality with an old candidate's full cone
  characterize a copy; equality with its punctured cone characterizes a clone.
  Necessity retains finite-cone and reduction premises. Birth excludes every old
  candidate in the current prefix. The dominant-child criterion concerns copies
  among the supplied children and does not exclude clones elsewhere.

`FiniteConeExamples` checks mixed-orientation separators, copy, clone and birth,
an exact redundant target without rooted lifting, an infinite source with finite
cones, empty atoms and sources, and a source universe above the formula universe.
It is built by the subject glob and stays outside the public umbrella. These
results preserve formula truth; dependent payloads and receipt identity require
their own comparison.

The weighted observers are split into these proof layers:

- `WeightedObserver.Cost` defines positive acquisition weights, distinct
  missing-subset sums, and the largest affordable critical sum.
- `WeightedObserver.CriticalGap` defines adjacent gaps between distinct global
  subset sums and proves their minimum bounds every local predecessor gap.
  The minimum requires a nonempty atom type; empty atom types have floor zero.
- `WeightedObserver.Frame` uses a membership mask and a valid critical threshold
  as a finite world. Its future relation retains acquisition costs and the
  threshold required by the continuation.
- `WeightedObserver.Execution` follows complete returned records through their
  actual returned owners. Coverage proves path accounting and forward
  preservation. Effect classification uses the source and complete return;
  the record type remains supplied by the caller.
- `WeightedObserver.Realization` derives rooted lifting and agreement for every
  supported intuitionistic formula from uniform singleton realization and
  classified predecessor coverage. Unit neutral spending is a separate,
  stronger sufficient condition.
- `WeightedObserver.GlobalMenu` supplies an exact neutral-menu correspondence
  contract over actual complete returns. For nonempty atoms and a nonempty menu,
  its minimum demand suffices exactly when it does not exceed the minimum
  critical gap. Necessity additionally requires every mask and natural credit
  to have a source representative. Uniform acquisition remains a separate
  premise for the derived all-formula exactness theorem. Empty menus and atom
  types have explicit statements, with no partial minimum.
- `WeightedObserver.Cardinality` counts the displayed worlds and bounds them by
  three to the number of atoms, independently of numeric weight magnitude.
- `WeightedObserver.Principal.Sectors` uses distinct global subset-sum residues
  as canonical sector starts. It proves ceiling-boundary constancy within each
  sector without enumerating every grid residue. Total potential is raw credit
  plus the acquisition cost of the present mask, solely an accounting coordinate.
- `WeightedObserver.Principal.Frame` defines a separate frame with a sector,
  mask, and boundary of a superset. Classification floors the quotient only
  after proving the affordable table is nonempty. Futures retain the sector,
  grow the mask, and decrease the threshold. Every displayed world has a
  concrete natural-credit representative.
- `WeightedObserver.Principal.Realization` handles nonempty global menus whose
  demands are all divisible by their minimum. Exact neutral accounting preserves
  the actual potential residue. Uniform acquisition and minimum-demand draining
  lift every abstract future from every representative through actual returned
  owners. Generic forcing transport gives agreement for every formula over
  arbitrary finite atoms and unbounded natural credits. `ReadbackComplete` is
  required only to realize the full displayed family, not for forcing exactness.
- `WeightedObserver.Principal.Cardinality` bounds sectors by the smaller of the
  grid magnitude and two to the number of atoms. A three-way subset witness
  gives at most six to the number of atoms displayed worlds, independently of
  numeric costs. Empty atom types give one world for every positive grid.

`WeightedObserver.Canonical` and `WeightedObserver.Examples` exercise explicit
policies and boundary cases. They are built by the subject glob and stay outside
the public umbrella. `WeightedObserver.GlobalMenuExamples` supplies a pure
complete-return menu execution. Weight two with demands two and three passes
without unit drain; weight one with demands two, or two and three, fails the
criterion. Controls retain refusals, an unbounded-top-class representative,
duplicate subset costs, and the empty cases. Failed applicability rejects this
threshold constructor; it does not establish infinitely many theories.
`WeightedObserver.Principal.Examples` reuses that complete-return execution.
Weight one with demand two has five displayed worlds; double negation separates
odd from positive even credits across all natural budgets. Demands two and four
pass the principal test, while two and three fail this strategy. Controls check
acquisition potential against changing raw-credit residue, exact breakpoint
endpoints, duplicate residues, zero-credit refusal, a million-sized grid with
two sectors, empty atoms, and lifts from actual residues two and four inside
the same grid-five sector. The principal constructor requires a nonempty menu;
its rejection alone is not an impossibility result. The example module stays
outside the public umbrella.
`WeightedObserver.NeutralSpending` derives reachability from
complete returns for one atom with acquisition cost one and neutral costs two
and three. Its separating formulas prove infinitely many theories across
natural-number initial budgets, ruling out any finite classifier preserving the
full language for that policy. `WeightedObserver.NeutralSpendingExamples` keeps
refusals, failed predecessor coverage, and equal-threshold states with different
theories as controls. These modules also stay outside the public umbrella.

The counterexample does not contradict the weighted theorem, whose predecessor
premise fails. It does not rule out bounded-budget observers or symbolic
evaluation. The resource theorem does not establish native identity,
compiler adequacy, executable authority, labelled receipt equivalence, or a
bound on accepted call count. A future generated-return instantiation must supply
its own correspondence and discharge every policy and realization premise.

`SymbolicForcing` certifies a fixed typed program over a nonempty positive neutral
menu. An accepted artifact covers every stored node and all natural credits in a
checked potential-phase interval, even when no finite full-language observer
exists. It reuses the actual complete-return execution and uniform acquisition
contracts. Neither finite actual states nor `ReadbackComplete` is required.

- `WeightedObserver.MenuReachability` accounts every actual path by original
  demand counts and realizes feasible coordinates at some returned owner. Equal
  coordinates do not identify arbitrary owners. Empty menus have separate exact
  energy and coordinate-realization theorems.
- `SymbolicForcing.Phase` normalizes by the menu gcd and checks homogeneous phase
  endpoints. Its preserved phase uses credit plus present-mask cost.
- `NeutralMinima` checks finite parent and edge equations, deriving attainable
  minimum expenditure and exact residue-tail membership.
- `Cutoffs` uses first-nonforcing cutoffs with tagged infinity. Its computable
  neutral and acquisition equations give exact implication semantics. Induction
  on missing atoms handles zero normalized acquisition cost.
- `Acceptance` binds the cost, menu and exact program to finite arithmetic and
  row equations. Acceptance implies forcing at every in-scope actual source for
  every stored node. The Boolean query, complementary nonforcing inequality and
  actual-return implication witness follow from that theorem.

`SymbolicForcing.Examples` keeps 27 controls, including shared nodes, arbitrary
credits, neutral holes, nonforcing distinct from negation, phase boundaries,
zero normalized acquisition cost, huge singleton normalization, empty cases and
rejected certificates. It stays outside the public umbrella. Acceptance is a
mathematical predicate; serialized checker correspondence, producer completeness,
complexity bounds and native execution contact remain separate obligations.

From `proofs/`, run `./verify-lean.sh Minerva` for the dependency and axiom-provider
checks and the subject build. Focused builds can name individual
`Minerva.Intuit.*` modules. From the repository root,
`cargo test --test proof_hygiene intuit_theorems_are_guarded` checks public theorem
guard enrollment.
