# Constructive transition matching, observation calibration and productivity

This subject owns recorded trajectories and data-producing matching.
The labelled transition system and `LTS.Path` remain owned by
`MinervaOrder.Spine`; this boundary neither copies nor renames them.

`Execution` stores each actual state and label as Type-valued data with a
Prop-valued legality certificate. Its projection certifies the canonical
path. Concatenation retains all intermediate states and label occurrences.
A proof that a path exists does not construct this trajectory.

`AffineCertificate` checks finite rational coefficient data independently of the
proofs that certify it. Modes may have different coordinate dimensions, and the
control graph alone admits an edge over each full coordinate space. The checked
identities `H = F L`, `C = D H` and `H_target A = B H_source` preserve the residual
`z = H x` through affine initialization and every supplied recorded path, including
the empty path. Equal initial summaries therefore give equal declared future
observations along the same admitted edge path. Offsets remain explicit.

Observation, literal interface descent and refinement are separate evidence.
Literal descent acts on the exact image of the original summary map; it does not
by itself preserve the declared observations. A refinement checks `q = p ∘ r`
and retains the returned summary's separately supplied observation or literal
evidence. `AffineCertificateExamples` exercises nonzero offsets, unequal and zero
residual dimensions, redundant coordinates, rejected coefficients, and interfaces
that retain observations without admitting a next-interface operation. Both
leaves are opt-in. They establish no synthesis, minimum dimension, shortest
witness, source-adapter, native authority or execution-cost claim.

`Selector` receives one full recorded concrete step, the current
abstract state and matching memory. It returns the abstract word, reached
state and next memory as data. It receives neither later trajectory data nor
legality or correspondence proofs. `Correct` separately certifies local
abstract paths, endpoint representation including memory, and exact flattened
observations. Observation maps can erase administration or emit several events.

`Selector.run` folds the supplied trajectory using that same selector at every
step. `run_append` identifies the extended result with the original selected
word followed by the suffix reply, starting at the original reached state and
memory. `Correct.run` certifies every such finite fold; applying it to each
recorded prefix needs no retrospective choice of a matching path. Empty
abstract fragments still carry the selected state and memory forward.

`Calibration` derives the existing local correctness contract from three
separate premises. `Uniform` compares invariant concrete sources with the same
projection and input key, requiring equal projected targets and observed labels
for every pair of legal steps. It does not consult the reference. `Samples`
supplies a legal, passing representative for every admitted projection/input
pair. Invariant closure then keeps every later source within that same domain.
The reference may still be wrong for a uniform implementation; passing samples
are the independent calibration obligation.

Its computable singleton selector emits the supplied event's observation and
projects the actual reached state, without reading correctness proofs or
choosing representatives. `correct` supplies the existing `Selector.Correct`
law, and `run` reuses its recorded-execution fold. The separate `path` law
transports canonical Prop-valued paths without extracting a trajectory from a
proof. `paths_agree` and `executions_agree` compare two supplied histories with
equal input words from invariant, equal-projection starts, retaining both their
observed words and projected endpoints.

Calibration is relative to the declared concrete step relation and observation
schema. Relevant returns, health or refusal-frame observations must be retained
in its labels when the claim requires them. Covering only sampled states does
not establish invariant closure. These laws do not supply a step, prove a call
terminates, or reflect blocking or finality. The generated sample application
lives separately in `Verification.KripkeQuiver.Calibration`.

`CalibrationExamples` checks an unbounded erased storage counter and an actual
recorded execution. Named controls distinguish passing rows with hidden
history, a uniform but wrong table, samples in a nonclosed invariant, and an
effect-only observation that omits a disagreeing return. Each missing premise
has a concrete bad step or history, rather than only an unprovable contract.

`Synchronization` composes calibrated components through the existing
`MinervaOrder.Spine.sync` product. It covers left, right and joint steps with
paired projections and the conjunction of component invariants. Component
input maps may differ; their observation map is shared. A separate
`CommunicationCompatible` premise maps each concrete communication result to
the corresponding reference communication result. Component closure preserves
the paired invariant, and the existing singleton selector and execution fold
retain the exact observed word and both projected endpoints.

Product correctness does not require product uniformity. The unrestricted
product may admit different successors under the same label, each represented
by a legal reference step. `SynchronizationExamples` pins that distinction,
an actual left/joint/right recording with nontrivial endpoint and observation
map, and a failed joint transport despite passing component tables when the
communication premise is absent. These laws concern the declared product;
shared-resource constraints need separate preservation evidence. Native
interference, input availability, behavioral hiding and finality remain
separate obligations. The generated application lives in
`Verification.KripkeQuiver.Synchronization`.

`CalibrationEvidence` packages the independent uniformity, sample coverage and
closure premises in `Calibration.Evidence`. The systems, invariant, projection,
input key and observation map remain explicit indices. Its named proof fields
can be established once and reused for correctness, exact path/run transport
and agreement between supplied histories. The existing selector computes from
step data; it does not read the package or select a sample witness.

Two component packages and separate communication compatibility supply the
existing product correctness, path and run laws. These methods preserve both
projected endpoints and the supplied observation word. They do not construct
product uniformity or a product calibration package. The semantic package also
does not retain a particular finite presentation's constructor equations,
numeric words, capacities or native ownership. The generated construction
bridges live separately in `Verification.KripkeQuiver.CalibrationEvidence`.

`CalibrationEvidenceExamples` reuses one package across recorded histories and
checks independent failures of uniformity, passing samples and invariant closure.
Product controls distinguish lawful transport from product uniformity and retain
the separate communication obligation. Both leaves are opt-in through specific
imports; the example leaf stays outside the public umbrella.

`RequiredInputs` states the separate current-source availability contract.
`Reflects` supplies a step of the canonical `LTS.relabel input` system for each
explicitly required key at an invariant source. Requirements are a declared
relation on projected states and input keys; they are not recovered from the
observation map. `required_step` combines this witness with calibration evidence
to retain the actual event, input key, observed reference step, projected target
and invariant closure.

`Covers` separately requires each reference step at a represented invariant source
to entail some required key. Together with reflection, it gives
`terminal_reflects`; calibration is unnecessary for this blocking implication.
Reachable endpoint coverage and finality remain separate premises for deadlock
transfer. The contracts do not choose a successful outcome, communication partner
or native execution. The generated finite-list checker lives in
`Verification.KripkeQuiver.RequiredInputs`.

`RequiredInputsExamples` distinguishes a calibrated current input from a blocked
hidden representative, vacuous requirements from reference-offer coverage, and
required joint inputs from available local interleavings. These leaves remain
opt-in; they introduce no process offer carrier or lifecycle contract.

`Composition` derives the composed fragment's endpoints while retaining its
recorded intermediate target state. Closed sequential selector composition is
pure data construction: each component keeps its own matching memory, and the
second component receives the first component's reached state. A separate
`Lawful` witness certifies the component behavior; the selector does not receive
that evidence. Composition is associative after reassociating the stored
intermediate fragments, and `toSelector` exposes the result through the existing
`Selector` interface.

`Examples` covers empty administrative replies, a two-step abstract reply,
two legal extensions of one selected prefix, and a reset-memory countermodel.
`CompositionExamples` checks composed fragments, separate lawfulness evidence,
associativity, and compatibility with `toSelector`. Both example leaves build
by default and remain outside the public umbrella.

`InfiniteRecording.Recording` supplies labels and specific legal edges for one
existing `LTS.InfiniteRun`. Its state stream remains the canonical run's stream;
labels are supplied data rather than selections from existential `Move` proofs.
Finite prefixes and segments retain those edges exactly. Folding one fixed
fragment selector preserves earlier raw replies, including invisible work. The
existing all-legal-edge `Lawful` contract certifies every finite selected prefix,
its reached relation and its exact observations. A weaker admitted-edge law
would need a separate admitted-input premise.

`InfiniteLifting.Productive` requires unbounded selected transition counts.
Decidable `Nat.find` search locates the least finite prefix containing each
requested output edge. Its label and reached state come directly from that raw
list; legality certifies the copied data. `lift` returns the existing infinite-run
carrier, and `outputRecording` retains the computed labels. `prefix_exact`
identifies every original selected prefix with the output's first equally many
edges, while `prefix_endpoint` identifies its reached state. This establishes
constructive productive lifting without choosing path witnesses.
`prefix_correspondence` exposes the reached relation, retained matching memory
and exact observations directly on those lifted prefixes.

`InfiniteLiftingExamples` covers empty replies between outputs, multi-edge
fragments, least adequate indices, entirely invisible productive work, and an
all-empty infinite input. A visible identity matcher also checks reached state,
retained memory and observations through the public correspondence theorem.
The all-empty input has lawful finite prefixes but fails
productivity; its halted abstract target has no infinite run. Finite safety or
infinite input does not imply transition productivity. Requiring observable
productivity would exclude valid entirely invisible productive runs.
Search terminates relative to the supplied productivity
proof and computable selector; no uniform cost bound is claimed.

`RankedProjection` relates a system `D` with labels `Option A` to a system `C` with labels
`A` through a state map `proj`. Label `none` marks an administrative step. `Projection` has four
premises: an administrative step keeps the image; a matched step projects with its label; a
terminal state projects to a terminal state; `C` is deterministic. `Ranked` adds a natural rank
that each administrative step decreases. Reverse lifting is derived from these premises, not
supplied. Finite paths, termination, infinite recorded runs and eventual quiet under a Boolean
`loud` predicate then correspond in both directions with equal matched words. Infinite runs reuse
`InfiniteLifting.lift`. `Pins` shows that an administrative loop without a rank, and a branching
`C`, each break the correspondence. The module is the S1 to S4 abstraction; it has no
machine, erasure or eta law, and does not check the premises for any machine.

`WordTesting` gives a system over the existing `LTS` a state observation `out`. A word
has a set of outcomes in `Option O`: the final observation, or the refusal mark `none` at
the first label with no successor. `Tree n` is the depth-`n` unfolding with a set of
subtrees per label; `treeEq` is literal equality of two unfoldings. Equal trees give equal
outcomes on every word of length at most `n` for every system. Under per-label determinism
the converse holds, unequal trees have a shortest separating word whose proper prefixes
agree, and the limit form follows. `Automaton` states the law for a partial next-state
function with `run : S → List A → Option O`. `Pins` shows that a branching system and a
refused run without the refusal mark each break the converse. The module is slice F1 of
; it has no reference machine, eta law or contextual equivalence.

`ComparisonGraph` compares a candidate and a reference `Automaton` with one label type.
`kind` puts each label at a pair in STOP (both refuse), ERROR (one refuses) or GO (both
step). `ExactAbs` maps a domain of pairs, closed under joint steps, to a finite `Q` with
an output bit `b`, a classification `k` and a successor `t`; alpha respects all three.
Theorem R (`agreeAll_iff_safe`): all words agree iff no reachable node is bad. Theorem W:
a separating word has a separating word of length at most the reachable node count `N`,
and an output difference one of length at most `N - 1`; so agreement through `N` gives
all words (`agree_of_agree_card`). Theorem C (`agreeAll_iff_reduce`): equal `List`
histories cancel from the comparator; the state keeps them. `SafeInv` is sound and gives
no node bound. `ComparisonGraphExamples` pins both bounds as attained, a family with an
invariant and no finite exact graph, and a merged graph with a spurious path. The module
is slice N1; it has no orbit reduction, numeric fragment or Rust certificate, and
checks the conditions for no machine.

`InfiniteComposition` connects the existing finite nested fold to the exact
recorded output of the first infinite lift. At every concrete prefix, the
composed reply retains the first endpoint and memory together with the second
reply's complete raw edges and memory. The second fold consumes the first
output recording at its selected edge count, with the original initialization.
Invisible intermediate edges remain inputs to that fold.

Writing `L1(n)` for the first selected edge count and `H(j)` for the second
selected count on that exact intermediate recording, the composed count is
`H(L1(n))`. Both stage productivity premises derive composite productivity;
the second premise cannot refer to another run or reset matching memory.
Supplied component moduli compose as `μ1(μ2(k))`, with their sufficiency proved
separately from the numeric computation. Direct composite lifting and successive
lifting agree on every full output edge, label, state and finite raw prefix,
beyond observation equality. The second lawfulness certificate is needed to
certify the final lifted run, while the count and productivity laws concern the
raw second fold.

`InfiniteCompositionExamples` checks empty first replies, multi-edge invisible
intermediate fragments and empty second replies with retained memory changes.
The erased-second-stage control keeps finite safety while rejecting composite
productivity. Initialization and intermediate-stage controls expose changes that
would invalidate exact composition. No recurrence, service, fairness, maximality,
or automatic combination of natural ranks follows from these contracts.

`GuardedProductivity.EmptyDescent` is a sufficient natural-rank contract for
productivity. Every related legal step with a full-empty reply must decrease
the rank of the exact reached concrete state, abstract state and matcher memory.
This includes empty environment actions and handoff resets within the declared
transition domain. Nonempty replies may replenish the rank; invisible nonempty
work counts as transition growth.

`boundaryRank` and `modulus` compute from the existing recording, selector and
rank without correctness or productivity proofs. Writing `L(n)` for the selected
edge count and `r(n)` for the reached rank, `gap_growth` proves
`L(n) + 1 ≤ L(n + r(n) + 1)`. The recursive modulus satisfies
`μ(0) = 0` and `μ(k + 1) = μ(k) + r(μ(k)) + 1`; `modulus_enough` proves
`k ≤ L(μ(k))`, which supplies the existing `Productive` contract. The bound
counts concrete transitions, without bounding their computation or elapsed time.
The rank is supplied, rather than synthesized, and remains sufficient rather
than necessary for productivity.

`GuardedProductivityExamples` checks invisible productive work, decreasing
memory with permitted nonempty resets, and rejection of an all-empty freeze,
a cycle of local phase resets, and a repeatable empty environment heartbeat.
Local administrative descent alone cannot certify the global contract.

`OpenLanguage.System` reads the canonical LTS over `Option A`: `none` is silent,
and `some a` retains the letter `a`. A system also has an input predicate and an
optional endpoint mark per state. `Reach` erases silent steps and appends letters.
`Open` is the open prefix language, and `Marked` gives one endpoint language per
mark. `WellFormed` holds five premises at every reached state. `Receptive` uses a
monitor that both sides share: at a quiescent state, the legal letters are exactly
the enabled inputs. `InputsAtCuts` puts every enabled input at a quiescent state.
`SilentProgress` is the existing `MustComplete` of the silent steps.
`FiniteBranching` and `MarkedTerminals` complete the list. `Runs` uses the existing
`LTS.InfiniteRun` with a supplied `Recording`. `runs_iff_open` is Koenig's lemma:
under finite branching and silent progress, a run retains an infinite word if and
only if all its finite prefixes are open.

`Exactness.Context` calls one input after each retained word. `Compatible` reads the
word only, so one predicate filters both systems. A finite outcome is a compatible
word with a terminal state and its mark, or with a stuck state and no mark. An
infinite outcome is a run with all finite prefixes compatible. `Exact` compares both
outcome sets under every context. `exact_iff` is Theorem V: for two
well-formed systems with one input predicate and a nonempty alphabet, `Exact` holds
if and only if the open languages and the marked languages agree.
`exact_of_languages` gives sufficiency, and `languages_of_exact` gives necessity
through `Context.follow`, which calls the letters of one distinguishing word.

`Adm` is the legal-word mask: each input letter of a word is legal at its position.
`System.Sound`, stated in `Exactness`, holds the premises of `WellFormed` without
`InputsAtCuts`. `ExactOn K` compares the outcomes under the contexts in a class `K` only.
`Compatibles input K` holds for the words that are compatible with some context in `K`.

`exact_on_iff` is the per-class form: for two sound systems with one input predicate,
`ExactOn K` holds if and only if the open and the marked languages agree on
`Compatibles input K`. It needs no `InputsAtCuts` and no nonempty alphabet.
`exact_iff_masked` is the masked form: over a nonempty alphabet, `Exact` holds if and
only if the languages agree on `Adm`. `InputsAtCuts` serves only to lift masked equality
to raw equality (`openLanguagesEqual_iff_masked`, `markedLanguagesEqual_iff_masked`).

`ExactnessExamples` has named controls. The cut pair has equal open and marked
languages and passes the checker's receptiveness rule on each side. Under the context
that calls `y`, H stops at a quiescent state without a mark and C does not: the pair is
not exact. H is not `Receptive` for the monitor of C, and no monitor makes both sides
`Receptive`. The pair is the control for the checker's rule within one side; it does not
show that `InputsAtCuts` is necessary for Theorem V. The loop pair puts a silent step
before each input, satisfies every premise, and is exact by `exact_of_languages`.

The premise and class controls:

| Control | Failed premise | Result |
|---|---|---|
| early-illegal pair | `InputsAtCuts` on X | Exact by `exact_iff_masked`; the open languages differ on a word outside `Adm`. |
| early-legal pair | `InputsAtCuts` on X | The languages agree; exact by `exact_iff_masked`. |
| split pair | `Receptive` on X | `InputsAtCuts` holds and the languages agree; not exact. |
| divergence pair | `SilentProgress` on both sides | Exact; the open languages differ. |
| empty-alphabet pair | nonempty alphabet | Well formed and exact; the marked languages differ. |
| HiddenSwitch, LateConstant | none | On the two constant contexts, HiddenSwitch is exact with `xyLoop` and LateConstant is not; both open languages differ from `xyLoop`. |

These leaves do not state more. Raw necessity (`languages_of_exact`) needs the class
of all contexts, a nonempty alphabet and `InputsAtCuts`. For a class `K`, `exact_on_iff`
asks for equality on `Compatibles input K` only; no length bound on that mask is stated.
No decision procedure is defined here. The checker's receptiveness rule compares the
quiescent states that one word reaches; it is weaker than `Receptive`, and the cut pair
is its named control.

`Adapter` gives the adapter model over arbitrary types. A `Canonical` plant H
has letter and silent rows. A candidate `Plant` C also has Observe rows on a
delivery, Choose rows on a view and a private value with one target per encoding,
and Receipt rows. A `Transducer` T is deterministic: an initial memory per initial
view and three update functions. `product` reads C x T as a system over pairs of a
plant state and a memory: Letter and Silent rows keep the memory, and Observe,
Choose, and Receipt rows move it through T. Each state has one of the three marks
`Success`, `Deadlock`, and `BlockedPending`. `AdapterExact` asks for `Exact` at every
anchor, with a monitor per anchor, and `adapterExact_iff` applies Theorem V at each
anchor. The leaf fixes no table encoding, size bound, or decision procedure.

`AdapterQuotient` states T7 over the adapter model. `Transducer.Congruence`
is an output-respecting right congruence over the cut alphabet: Observe per
delivery, Receipt per receipt, and Choose per view and private value, with the
encoding as the only output. `Transducer.quotient` gives T/s: Observe, Choose, and
Receipt read a representative of a class. `quotientRel` keeps the plant state and
maps each memory to its class. `quotient_bisimulation` proves that it is a
bisimulation of C x T and C x T/s, and `mark_quotient` proves that it keeps marks.
`Transducer.OneRoot` is the operation-reset law; the quotient keeps it with the
class of the root. The language and exactness consequences are in
`Minerva.Integration.AdapterQuotient`. `SeparatedSet.card_le` states the lower dual
that names: when exactness distinguishes each pair of words of a `SeparatedSet`
by one experiment, every exact adapter with well-formed sides has at least as many
memories as the set has words, in every memory law. `Separates.quotient` keeps the
separation in T/s, `confined_of_marked` and `confined_of_open` read refused encodings
off Choose-free, Letter-free paths from an anchor, and `CaseSplit.Certifies.le` bounds
every adapter of a case split on encodings at free positions. No minimality is stated.

`AdapterSample` states case splits over partial samples at the profile level of
`AdapterQuotient`. A `ProfileSample` labels some binary words with an output bit and
leaves the others free; `Completes T i L f` says that the output of T after each
labelled word of length at most `L` is its label. `sampleSep` asks for a suffix within
depth `L` with defined, different labels after two words, and `separates_of_sample`
proves that words pairwise separated in a completed sample are separated by T.
`SampleSplit` splits on the output at a word, and the executable `SampleSplit.check`
asks for at least `k` pairwise separated words at each leaf under the labels of its
branch. `check_sound` proves that an accepted split bounds every completing machine:
it has at least `k` memories. Completeness of the checker is not proved.
`AdapterSampleExamples` checks by kernel evaluation a depth-three core at 4 and the
parity sample x1 xor x4 at depth 4 at 5.

`AdapterSampleDiameter`, `AdapterSampleCoding`, `AdapterSampleSplitSize` and
`AdapterSampleGap` answer two non-claims of `AdapterSample`. Kleitman's diameter theorem: a
family of diameter at most `2 r < m` on `m` points has at most `ball m r` members
(`card_le_ball_of_diameter`, through Katona's theorem in union form,
`card_le_ball_of_union`), beside a weaker pair-counting bound with no hypothesis on `r`. In the
sample of a binary Cayley graph separated words have adjacent vertices (`sampleSep_level`), so
a completing machine colours the graph (`pow_le_mul_card`). An accepted split over a sample whose
separated sets have at most `w` words has at least `2 ^ ⌈(k - w) / (L + 1)⌉` leaves
(`check_leaves`). The family `farSample r`, of depth `6 r + 1`, has separated-set bound 2,
exactly 2 for `r > 0`, and every completing machine has at least `(32 / 27) ^ r` memories
(`farSample_card_tight`), at least 317 at depth 145 (`farSample_317`); the minimum outgrows every
polynomial in the depth (`farSample_superpoly`). No exact minimum and no upper machine are
claimed. The four leaves add 44 exact axiom guards.

`AdapterCutoff` states the memory cutoffs over the adapter model. An
`Instance` holds H, C, the input predicate, a monitor per anchor, and the anchors;
the adapter T is separate. `Instance.Good` asks that H and C x T are well formed at
each anchor and that T makes C exact. `Instance.ExactWithin` and
`Instance.FiniteExact` count memories over `Fin m`. `NoComputableCutoff` says that no
computable bound on the index suffices, and `NoComputableCutoff.size` proves the size
form from it for each computable size. `SufficientCutoffOn.mono` restricts a class
cutoff to a subclass. `NoComputableCutoff.on` proves the class form: when each
instance of a family is in a class, no computable size bound suffices over the class.
`HardShape` names the fragment of the hard family. `RepairA.noComputableCutoff`
proves the Repair A assembly: a computable sufficient bound decides the halting
problem by bounded simulation.
`Instance.GoodRelabel`, which says that a renaming of the memories keeps `Good`, is
stated, with its proof owed.

`AdapterHard` defines the hard family over a Mathlib TM0 source over `Bool`: the
configuration stream `enc`, the forcing monitor D, H, C with a lane choice and one
Choose row per round, `hardOf M inp`, and `hard U inputOf` over `Nat.Partrec.Code`.
It proves the response factorization (by definition), the injectivity of `enc`,
distinctness before the first halt, the bounded clock law, the soundness of the lane
and H readings (`open_of_laneRun`, `open_of_hRun`), their completeness
(`laneComplete`, by an inversion of `Reach`), the lane invariant (`laneRun_live`
before the verdict, `laneRun_tail` at and after it), and the cardinality step
`lower_of_forced`. `theoremN_of` and `firstHaltMemoryLowerBound_of` prove the
assembly of `TheoremN` and `FirstHaltMemoryLowerBound` from `HaltingWitnessAll` and
`ForcedResponseAll`. `AdapterForcing` proves `ForcedResponseAll` and
`FirstHaltMemoryLowerBound`, and `AdapterWitness` proves `HaltingWitnessAll`,
`TheoremN`, and `HardInstanceShape` (under a finite control type). `AdapterLeast`
gives the least memory of each halting hard instance. `AdapterSource` proves
`SourceExists`. The carrier scales: the hard family is a plain
function over carriers that the control type fixes, with memories `Fin m` for
unbounded `m`, and only the index needs `Primcodable`.

`AdapterForcing` proves forced response for the hard family. `Covers M inp T` says
that C x T admits every word that H admits, and `covers_of_good` derives it from
`Good` through Theorem V and `laneComplete`. `hRun_live` and the admission rules
`admits_pass_iff`, `admits_fail_iff`, `admits_ok_iff`, and `admits_data_iff` give
the run of H on a word with no verdict. On a self-guessing script (`selfRounds`),
the discrepancy flag of each lane stays `false`, so no lane admits `pass` after the
next round (`laneRun_self_pass`), while H admits `pass` after the first violation
(`hRun_script_pass`). `aStep_first` and `aStep_succ` are the correctness of the
successor check over TM0 tapes, and `flag_init` and `flag_adj` give the round flags
of the initial and the adjacent experiments. `forced_of_covers` proves forced
response by induction on the time, for every memory type. `forcedResponse`,
`forcedResponseAll`, and `firstHaltMemoryLowerBound` follow: a good adapter of a
source that first halts at `t` has at least `t + 1` memories. `theoremN_of_witness`
derives `TheoremN` from `HaltingWitnessAll`.

`AdapterWitness` proves finite completion for the hard family. `good_iff_response`
proves that an adapter of `hardOf M inp` is good exactly when it answers each
trigger with the configuration stream of the source, for every memory type. C x T
admits no word that H refuses, for every T (`hRun_of_laneRun`). H and C x T are well
formed at the anchor, for every T (`hardOf_valid`, `hardOf_lawful`), and no state
has a mark. An adapter with the genuine responses finds no violation on its own
guesses (`selfQuiet_of_response`), so a lane with a discrepancy publishes each
`pass` that H admits. After a halt at `t`, the trace adapter `trace M inp t K` has
the genuine responses with `(t + 1) * (K + 2)` memories, where `K` bounds the tapes
up to time `t` (`exactWithin_trace`). `haltingWitness`, `haltingWitnessAll`, and
`theoremN` follow; `theoremN` proves `TheoremN` as stated. `hardOf_goodRelabel`
proves `Instance.GoodRelabel` for the hard instance, with memories in `Type`. The
content of `theoremN` rests on `SourceExists`, one fixed machine with `Universal`
and `ClockComputable`. `hardInstanceShape` proves `HardInstanceShape`. With a finite
control type, each hard instance has one anchor, no Observe and no Receipt rows, each
Choose row alone at its state, at most one microstep between two letters, and
finitely many reachable states of H and C. `DSt Q` is not a finite type, because the
initial check holds a position in `ℕ`; `iStep` keeps the position at most
`inp.length + 1`, so the reached states of D are in a finite set. The bound 1 is sharp
(`plant_not_microstepsBounded_zero`). H reaches finitely many states exactly when
the control type is finite (`finite_reach_canonical_iff`).
`noComputableCutoffOn_hardShape` gives Theorem N over the fragment. The fragment
form needs a source with a finite control type; `AdapterSource` gives one.

`AdapterLeast` gives the least memory of every halting hard instance. For a source `M`
that first halts at time `t` on the input `inp`, `leastMemory` proves that a good adapter
of `hardOf M inp` with at most `m` memories exists exactly when `least M inp t ≤ m`, with
`least M inp t = t + 1 + |D| - min (t + 1) (K* + 1)`. `D` (`suffixSet`) is the set of the
proper suffixes of the configuration streams up to time `t`. It is finite
(`suffixSet_finite`), because beyond a tape bound every suffix is the blank stream. `K*`
(`tapeExtent`) is the least tape bound up to time `t`: one more than the largest marked
distance, or 0. The lower bound `card_le_of_good` holds for each tape bound: the trigger
memories up to time `t` are distinct, each suffix is the waiting stream of a memory, and
the trigger memories carry at most `min (t + 1) (K + 1)` suffixes. The upper bound
`exactWithin_up` holds for a sharp tape bound: the adapter `up` has a waiting memory for
each time up to `t` and a memory for each other suffix, and it needs only the halt at `t`.
`least_bounds` gives `max (t + 1) (K* + 1) ≤ least M inp t ≤ (t + 1) * (K* + 1)`, below
the trace bound of `exactWithin_trace`. `least_eq_succ_iff` proves that the lower bound
`t + 1` holds with equality exactly when `|D| = K* + 1` and `K* ≤ t`.
`leastMemory_compute` states the same law with the decidable form `leastCompute`, so the
least memory of a concrete source is a `decide` goal. The locality bound
`suffixCount_le_local` proves `|D| ≤ K* + 1 + Σ_{n ≤ t} min (2 * n) K*`, through the
head-offset invariant `Offset`, so `least M inp t ≤ 1 + K* + t * (t + 1)` when `t ≤ K*`
(`least_le_local`). The exact worst case for given `t` and `K*` is open.

`AdapterPeriodic` drops the halt. `finiteExact_iff_returns` proves that the hard
instance `hardOf M inp` has a good adapter with finitely many memories exactly when
the run returns: `run M inp (t + 1) = run M inp a` for some `a ≤ t` (`Returns`). A
halted run stutters, so a halt is the case `a = t`. `FirstReturn M inp a t` adds
that the configurations up to time `t` are pairwise distinct; a run that returns has
a first return (`exists_firstReturn`), and its two times are determined
(`FirstReturn.unique`). For a first return, `leastMemory` proves that a good adapter
with at most `m` memories exists exactly when `least M inp a t ≤ m`, with
`least M inp a t = t + 1 + |D| - min (a + 1) (K* + 1)`; `D` and `K*` are the suffix
set and the tape extent of `AdapterLeast` up to time `t`. At `a = t` this is
`Least.least M inp t` by definition (`least_self`), and `leastMemory_of_firstHalt`
reads the halting law from the general one. In the lower bound `card_le_of_good`
the trigger memories are distinct up to their first repeat, which lies on the cycle
of the run at least one period after the memory it repeats (`FirstReturn.gap`). A
waiting stream that repeats and is blank from some position is blank on its whole
cycle, so the trigger memories carry at most `min (c₀ + 1) (K + 1)` suffixes, where
`c₀ ≥ a` is the time that their first repeat returns to; the `c₀ - a` extra trigger
memories pay for any excess over `min (a + 1) (K + 1)`. The upper bound
`exactWithin_up` uses a copy of the adapter `up` of `AdapterLeast` with the waiting
step from `t` back to `a`.
`succ_le_least` gives `t + 1 ≤ least M inp a t`, and `least_of_blank` gives equality
when no tape has a mark. `not_finiteExact_of_injective`: a run with pairwise
distinct configurations has no finite good adapter. The module does not decide
whether a run returns and states no computability result for `FiniteExact`.
`AdapterPeriodicExamples` has two sources. `bounce` never halts and returns at time 2
to time 0, so its least memory is 2 (`bounce_leastMemory`), and `parity_good` proves
the two-memory adapter `parity` good at every time. On the input `[true]` the same
cycle carries a mark: the tape extent is 1, the suffix set has two elements, and the
least memory is 3, one more than the number of configurations
(`bounceMark_leastMemory`). `grow` marks a cell and moves
right for ever; its configurations are pairwise distinct, so its hard instance has
no finite good adapter (`grow_not_finiteExact`).

`AdapterClock` connects the run of a TM0 source to the Mathlib evaluation and proves
the clock computable. `eval_dom_iff` proves that the domain of `TM0.eval` is the
existence of a first halt, and `mem_eval_iff'` proves that its value is the right
tape at the first halt. The list simulator holds a configuration as a control, a
scanned symbol, and two lists, with no quotient. `lstep_toCfg` proves that its step
commutes with `TM0.step`, and `haltedBy_eq_list` proves that its clock is `haltedBy`
for each bound. With a finite primcodable control, `primrec_haltedBy` proves that
`haltedBy` is primitive recursive in the input and the bound, and
`clockComputable_of` and `clockComputable_fin` give `ClockComputable` from a
computable input map. The clock counts the steps of the machine itself.

`AdapterSource` proves `SourceExists`, so Theorem N has content. The route is the
Mathlib chain: a code bridge to one universal `ToPartrec` code at input 0, TM2
(`PartrecToTM2`), TM1 over the chain alphabet (`TM2to1`), TM1 over `Bool` (`TM1to1`
with a block code), TM0 (`TM1to0`), the first halt (`eval_dom_iff`), and the
reification of the finite support to `Fin n` (`reify`), with the same first halts at
the same times. Mathlib states no evaluation theorem for `TM1to1`; `tm1to1_dom`
derives the evaluation domain from `TM1to1.tr_respects`. Only the evaluation domain
moves through the chain, and the clock counts the steps of the fixed machine. The
input map writes the code number in binary on the main stack, through
`TM2to1.trInit`, in blocks, and `primrec_inputOf` proves that it is primitive
recursive. `sourceExistsFinite` and `sourceExists` follow. `sourceExistsPrimrec`
proves the primitive recursive form `SourceExistsPrimrec`: the control is `Fin n`
with a start control, and the input map and the clock are primitive recursive in the
code and the bound; `sourceExistsFinite_of_primrec` derives `SourceExistsFinite` from
it. `theoremN_content` gives one fixed universal machine with a computable clock and
a finite control: its hard family has no computable memory cutoff and is in the
fragment with the bound 1. The
universal code, the block code, and the reification come from choice, so the kernel
does not run the machine. Nothing of the no-cutoff statement is owed.
`Instance.GoodRelabel` for a general instance stays owed in `AdapterCutoff`.

`AdapterHardExamples` has five sources: `tiny` first halts at time 2, `bounce` has
no halting row, `stop` halts at once, `zigzag` first halts at time 4, and `erase`
halts on a blank and writes the blank over a 1. Kernel
`decide` proofs give their first halts, the responses of the adapters `five`,
`three`, and `parity` for small times, distinct trigger memories of `three`, the
right-move check, the halting witness word of `three`, and the word `wrongWord` that
H admits and no lane of C x `wrong` admits. `wrong_not_good` proves that `wrong` is
not good, and `tiny_lower` proves that every good adapter for `tiny` has at least 3
memories, for every initial memory. `three_good`, `five_good`, and `stopOne_good`
prove by a finite check (`response_of_check`) that these adapters are good, so
`three` attains the lower bound `t + 1` for `tiny`. `trace_tiny_good` proves that
the trace adapter of `tiny` is good with 9 memories; it is not a renaming of
`three`. `zigzag_not_good` proves that no adapter with 5 memories is good for
`zigzag`, and `zigzag_bounds` proves that no good adapter has 5 or fewer memories
and that one has 15: the lower bound `t + 1` is not attained in general.
`six_good` proves that the adapter `six` is good for `zigzag`. `least_tiny`,
`least_stop`, `least_zigzag`, `least_erase`, and `least_erase_nil` give the least
memories by `decide` through `least_eq_compute`: 3 for `tiny`, 1 for `stop`, 6 for
`zigzag`, 5 for `erase` on `[true, true, false, true]` (the lower bound `t + 1`, with
`K* = 3`), and 1 for `erase` on the empty input. `zigzag_least` follows from
`leastMemory`: a good adapter with at most `m` memories exists exactly when `6 ≤ m`.
The `tiny_clock` gives the clock of `tiny` at the bounds 1
and 2, and `list_agrees` proves by `decide` that the list simulator agrees with
`haltedBy` on `tiny`, `bounce`, `stop`, and `erase` for the bounds below 12; `erase`
adds a halt on one scanned symbol only and a blank write. `mutant_clock` proves that
a clock one step ahead breaks the specification of `haltedBy_iff`. The `#guard`
evaluations are evidence, not theorems; their reading of the languages
rests on `laneComplete`. A determinized check finds no mismatch for `three`, `five`,
`parity`, and `stopOne`; for `parity` this stays evidence in that module, and
`AdapterPeriodicExamples.parity_good` proves it. For `tiny`, a word
refutes each adapter with one memory and each adapter with two memories and initial
memory 0; `hardOf_goodRelabel` proves that the restriction to initial memory 0 loses
no generality. `tiny_hardShape` and `stop_hardShape` place the instances of `tiny`
and `stop` in the fragment.

The information contract here permits the full recorded concrete step.
Correctness does not imply implementability from public observations alone,
uniformity across hidden strategies, horizontal shared-resource composition,
or progress. A caller must supply the initial abstract state, memory and
representation, as well as the fixed selector and its local correctness law.
Finite matching and conditional infinite lifting provide no native Rust or
compiler trace claim. Infinite lifting accepts explicit productivity, which the
guarded leaf derives from a supplied global empty-step rank. Establishing that
rank for an operational consumer, transporting fairness and characterizing
finite maximal endpoints remain separate obligations.
The separate `Verification.DependentPayload.WriterEnvironment` contact binds
it to actual generated producer receipts and changing entry residuals.

`SeparatorBelief` represents a support as the join of local fibers over one
shared hidden separator. Normalization removes a mode if any factor has an
empty fiber. Every remaining local row extends to a joint state. An exact
factor update requires the labelled reference edges of the whole segment to
coincide with `Segment.Step`. The segment fixes the separator and dormant
values. Its availability and active outcomes depend only on the separator
and active values. Under that premise the update computes the exact relational
image, and the rooted path theorem composes the images from exact roots.

`Segment.common_action_iff` separately checks a supplied legality predicate
and successor existence on the normalized active rows. Use the complete
action relation before filtering by an outcome. Injective separator renaming
preserves the join when the schema has at least one factor. The opt-in examples
check where applying local images can add impossible worlds.

## Typed exit testing

`TypedExitTesting` indexes commands by the public view, including the authority
available at each decision. Every actual row of an admitted command either pairs
a delivered response with its exact successor or specifies a source terminal
with its own acceptance convention. All rows sharing a response use one client
continuation. Total rows and bounded client depth give complete suffix endings.
Mathematical clients may use arbitrary Lean functions of the supplied views
and responses. The admission predicate can restrict them to interpretations of
a chosen executable language.

`safeAcceptWith_iff_exitOKWith` fixes a module policy and compares safety of the
composite with safety of private cuts and the one client's must filter at
every reached handoff. At a fixed entrance,
`restrictedSignature_iff_preserves` characterizes inclusion from one module's
signature into another's. Each module may choose its own policy for each
client admitted by their common predicate. An executable application needs
correspondence for its client language, legal rows, admissible policies and
exact delivered state. The observation allows safe internal nonexit and assumes fresh client entry
without callbacks. Completion and feedback require further evidence.

`TypedExitTestingExamples` shows that one affine probe separates every pair in
the coupon fixture. Realizing the two-bit conjunction needs two probes.
Opaque clients cannot distinguish a controller's choice from
the environment's choice of the same exits. The controls also check adverse
rows sharing a response, the source-terminal convention and an unsafe prefix
before any handoff. A public bit separates in the full mathematical language.
The executable language of two uniform halts cannot inspect it. Separate
controls reject unauthorized choices, dead ends, unsafe handoffs and rejected
module terminals even with an immediately passing client.

Lake builds `TypedExitTesting` and `TypedExitTestingExamples` by default.
Consumers import the individual leaves explicitly.

## Affine probe budgets

[`AffineProbeBudget`](AffineProbeBudget.lean) records spend along actual typed
client rows. The charge belongs to the public command and applies to terminal
and continuing rows. The interface still owns permission and the remaining
authority. An arbitrary client's cap is checked on every run from the relevant
starts, including the alternatives to a negative witness.

`trim` inserts a passing halt before an unaffordable command. Its output
preserves every affordable rejected ending and spend, and bounds all runs.
When the charged domain includes every negative state, threshold feasibility
is equivalent to one client with an affordable rejection at each negative
and no affordable rejection at each positive. An admission predicate for
executable clients needs a trimming closure proof. Row-dependent charges
require a separate model.

`feasible_iff_derivable` uses a bounded-depth derivation, keeping one child per
declared public response and routing each negative through an actual row.
Finite response alphabets make the derivation finitely branching. A
`LosingCertificate` excludes both halts and blocks each affordable action
and every legal family of negative routes. With finite responses,
`infeasible_iff_exists_losing` also supplies a semantic losing set.
`optimum_of_losing_predecessor` checks a winning client and losing evidence
at the previous budget against the same interface. Finding these witnesses
or computing the losing set is a separate algorithmic obligation.

[`AffineProbeCover`](AffineProbeCover.lean) specializes the typed client to
total deterministic static probes and a fixed exchangeable stock. With one
positive state, a client induces a list of probes on its accepting path.
Every negative must disagree at some listed probe. Conversely the same list
compiles to a client that rejects at the first disagreement and bounds the spend
on every state. `threshold_iff` checks both the fixed stock and the spend cap.

[`AffineProbeBudgetExamples`](AffineProbeBudgetExamples.lean) checks the free
selector with one consumable slot. Its must filter is the conjunction and its
may filter is the whole carrier. A budget-zero losing certificate covers
arbitrary repetitions of the free selector. A cheap negative rejection can
coexist with an expensive alternative, even when all positive runs are free.
The passing trim repairs the uniformly charged fixture. The row-dependent
fixture makes a charged use and a free relinquishment share the same public
view after the probe. Every exact client in that fixture must spend on at
least one run. The three leaves are opt-in through specific imports and
built by the default transition target.

### Spend on actual rows

[`PairedRowSpend`](PairedRowSpend.lean) attaches a nonnegative cost to each
actual return or terminal row. Erasing costs gives the exact original
interface, so one typed client still takes the same child for all rows of a
public response. The command-uniform case recovers `AffineProbeBudget.Runs`.

When each reached state has an attained maximum spend, the universal budget
check can keep those maxima. An absent entry means the state is unreachable.
The concrete state must determine all future priced rows at that public view.
Unbounded spends at a reached state violate every finite cap. The finite
update needs a finite predecessor carrier and the exact finite charge set
for each predecessor, response and successor. When every reached row of a
response has a common price, a common past spend stays common at the
delivered case. The signed rule checks positive terminals and routes a real
failure per negative, while checking the cap on every budget-relevant
alternative.

The classwise update folds attained history maxima over a finite source
class carrier. For one command and reply, each concrete source in a class must
have the same attained maximum charge into each target class, or all must
lack such a row. The class fold gives the exact maxima of the projected
concrete successor history. The representative that attains the prefix
maximum can also take a row attaining the class charge. Zero spend and
unreachability have distinct entries.

[`PairedRowSpendExamples`](PairedRowSpendExamples.lean) checks two fixed
slots and one shared reply. Swapping the association between a spend and
its successor preserves both marginals and increases the required cap
from one to two. A free rejection and an accepting over-budget alternative
can coexist at the same negative entrance. The class controls check an
attained update, two ways pooled fees can invent a total, and the distinction
between a reachable zero and an absent class.

[`SingleSlotReplay`](SingleSlotReplay.lean) credits at most one slot on each
priced row and requires positive spend for that credit. For each slot the
row leaves uncredited, a related entrance can replay the same reply and
reach a related successor, or end with the same source reason. The replay
can carry its own charge. If each slot has a related entrance with no
passing ending, a passing run must earn every slot's credit and spend at
least the number of slots.

### Endpoint observations

[`PairedRowObservation`](PairedRowObservation.lean) matches each continuing
row with the same reply, a related successor and at least the original
charge. At source terminals it checks reason support and cost domination
independently. Symmetric matches preserve every typed client's ending
support and all-run budget caps. For a class key, equal reply-to-class
maximum fees, equal terminal reason support and an equal attained maximum
across all terminal rows give such a match.

[`PairedRowObservationExamples`](PairedRowObservationExamples.lean) swaps
the prices of two terminal reasons. Each client still sees the same
possible endings and caps. A second table keeps the terminal maximum
fixed and changes which reason can occur, so a one-command test
distinguishes the states.

[`PricedSpine`](PricedSpine.lean) keeps one actual run in a client that
follows at most one reply at each command. An off-path reply pays its
actual charge before halting at a chosen fallback verdict. Totality
ensures that every pruned run has an original counterpart costing at
least as much. Every pruned ending other than the fallback was already
possible. Ending and budget separators therefore admit a spine at the
same depth. [`PricedSpineExamples`](PricedSpineExamples.lean) checks an early
terminal, a terminal-only final command, and an off-path reply whose
incurred fee still determines worst spend.

[`FixedCapHistory`](FixedCapHistory.lean) characterizes contextual
equivalence at one cap for arbitrary paired histories. Each query follows
a public spine and tests liveness, a source reason or the cap. Its
residual carries the source reasons available earlier and whether every
earlier alternative stayed within budget. Query agreement preserves
every client's endings and cap. Each query compiles to a typed spine
when public replies have decidable equality. A concrete difference in
verdict, source reason or budget yields a query of no greater depth
than the witnessing client.

[`FixedCapHistoryExamples`](FixedCapHistoryExamples.lean) checks both
masks independently. An earlier source reason can hide a later local
difference in that reason. An expensive alternative can make both roots
unsafe before the selected reply. A later reason can still separate two
already unsafe histories. The controls also cover an empty history,
nonzero prefix fees, a free cycle and a command without replies. A
separate control preserves all pooled observations even when a newly
included negative has no rejecting run. Signed rule routing must
retain each negative's own witness.

[`FixedCapNormal`](FixedCapNormal.lean) represents an affordable residual
by attained capped peaks and an unsafe residual by ordinary support. Both
carry the earlier source reasons. This representation commutes with every
typed reply and agrees with the executable peak update on affordable table
actions. Directional subsumption grows possible endings and risk together,
so ending support and the cap test have opposite variance.

[`FixedCapCutoff`](FixedCapCutoff.lean) bounds a shortest separating
query by the number of reachable normalized pairs. A final command can
use the full bound even if it has no reply.
[`FixedCapTableCutoff`](FixedCapTableCutoff.lean) derives finiteness and a
cardinal bound from the actual rows of an exact table. Only reasons
appearing in the rows can change their bits. The normalization and
cardinality proof are semantic. [`FixedCapNormalExamples`](FixedCapNormalExamples.lean)
checks the sharp one-node bound, correlation between price and endpoint,
an empty posterior after overflow, and a table with one actual terminal
reason in an infinite alphabet.

### Finite fixed-budget rules

[`PairedRowBudget`](PairedRowBudget.lean) uses complete enumerations of the
typed views, states, commands, replies and actual priced rows. Each reached
state carries an attained prefix peak within the cap. Before advancing,
the cost check examines every actual row from each reached state, including
source terminals. Each reply indexes the maxima of its actual priced
arrivals once using the target state's hash. A missing target has an empty
peak even when another target is reached at zero spend.

[`PairedReplyPeaks`](PairedReplyPeaks.lean) prepares the attained
maxima of all replies in one index on the delivered reply and its typed
target. The rules group positive and selected negative targets by reply.

[`PairedRowBudgetRules`](PairedRowBudgetRules.lean) enumerates halts and
actions for a signed obligation at that cap. It preserves every positive
successor and asks for one actual route to failure per negative. Negative
targets come from one continuing row per negative lacking a rejected
source terminal. One child handles all rows of each declared reply. Its
budget covers the whole posterior, including paths outside the chosen
negative witnesses. The local soundness and completeness rules relate
these choices to typed clients with the same signed verdict and all-run
cap. Mandatory targets seed the route mask before other choices are
combined. A keyed set coalesces unions before decoding actual targets.

[`PairedRowBudgetSolver`](PairedRowBudgetSolver.lean) searches the premises
reachable from one supplied goal. [`FiniteRuleSearch`](FiniteRuleSearch.lean)
admits a rule only when all its premises already have witnesses. It keeps
each winning witness for reuse at later goals. Between breadth layers,
each blocked rule watches a missing premise. When that premise wins,
only its dependent rules are queued again, with their unchecked premise
suffixes. Hash indexes locate reached
goals, witnesses and waiting rules. Goal keys use a caller-supplied view
hash and the exact state vector. Each explored action shares its prepared
child lookup between premise enumeration and witness construction. The
winning witness widens immediate
child clients once and indexes them by their typed replies. Children
already at the required depth can be reused after a type cast. The search
returns as soon as the root
wins. It propagates certified halts and one-command tests before
enumerating the next layer's action routings. A one-command test passes
on replies any positive can emit. The proof checks the signs and costs
on their required domains. A free cycle cannot establish its own
premise. Finiteness of the capped goals bounds the search without a
supplied depth cutoff.

A successful result contains a typed client and its signed and cost proofs.
A losing result contains a list of goals including the supplied goal.
`checkLosing` checks that every rule at each listed goal has a listed
premise. A legal halt or fitting one-command client at any listed goal
rejects the list before action routing is enumerated. The checker
indexes the list and regenerates all rules directly from the table.
The soundness theorem rules out every finite client for a checked list.
Solving and checking need view, state and reply hashes. The reachable
graph and the enumerated negative choices can be large. The search covers
finite exact tables at the supplied cap.

[`PairedRowBudgetExamples`](PairedRowBudgetExamples.lean) checks a free
cycle where one cheap rejecting terminal coexists with an over-budget
alternative. It checks both sides of the threshold and rejects a losing
list missing the other phase. A second control checks that the rules
choose one continuing target for a negative with two possible targets.
The search controls run the client returned for a long free chain,
recheck a losing paid-retry graph at cap 32,768 and another with 1,024
declared states and two reachable states, solve a two-command test with
4,096 replies and one routing, and discover a terminal
classifier before expanding its sibling's independent negative routes.

### Positive protocols and prices

[`PostedPricePruning`](PostedPricePruning.lean) halts with rejection when
the positive posterior first becomes empty, including at the root.
Positive ending and spend pairs are unchanged. Each negative input still
has a rejecting run, which can end at the new halt and spend less.
A posted command price bounds all actual fees and can be exact on a
returning-row-closed invariant containing the positives. Under that
contract the positive-only and all-run feasibility thresholds are equal
for the same signed obligation. When a reply causes the cut, some
positive run pays that command's posted price.
[`PostedPricePruningExamples`](PostedPricePruningExamples.lean)
has a hidden surcharge on the same reply and successor. Its positive
optimum is one and its all-run optimum is five.

[`CommonPositiveProtocol`](CommonPositiveProtocol.lean) specifies a
machine that predicts the full continuing reply and next control, or
the verdict of a source terminal. Each represented state realizes the
prediction through actual rows. At posted prices all its runs have the
predicted spend and verdict, and retain their actual source reason.
A product projection and the sequential returnability law are separate
obligations for a sum theorem.

### Checking fixed-cap comparisons

[`FixedCapTableEvaluation`](FixedCapTableEvaluation.lean) evaluates typed
queries over exact priced rows. Command-wide scans collect observations
and index continuing rows by typed reply and target. The affordable
fold keeps attained peaks. Overflow retains reachable support and
accumulated reasons. Budget probes include all alternatives of the
issued command, even when it has no reply. Separator replay keeps the
current support or peaks and, for a source query, one bit for its reason.

[`FixedCapCover`](FixedCapCover.lean) proves a directed cover sound by
induction on queries. A link grows the left residual, shrinks the right,
and supplies at least the remaining horizon. Cyclic obligations are
valid. Two orientations give agreement for every typed client through
the horizon. A replayed separator and agreement through the preceding
depth prove a minimum.

[`FixedCapCoverCheck`](FixedCapCoverCheck.lean) checks a finite indexed
family against an exact table and roots. Its reason registry covers actual
row labels and earlier labels supplied with the roots. Each node carries
its present reasons. A final command checks the labels emitted from its
left support. Reply links check inherited and emitted reason inclusions
once per command and distinct target index. Each declared reply still
has its own typed link, support, cap and horizon checks. The checker
recomputes local observations, derivatives and cover comparisons. The client theorems
require equalities binding the supplied normalized nodes to the intended
histories. A depth-zero separator needs only replay. The examples check
terminal-only calls, absent and misdirected reply links, view changes,
present zero, empty saturated support and a command with many declared
replies and emitted reasons.

### Shortest replay and join certificates

[`FixedCapCoverDepth`](FixedCapCoverDepth.lean) substitutes an actual
arrival of no greater depth at a harder pair while preserving its
separating suffix and channel. Final probes use one command. The finite table
controls distinguish a late representative from an earlier usable
route and a final probe from a pending current probe in the same
queue layer.

[`FixedCapJoin`](FixedCapJoin.lean) computes same-view union of supports
and source masks, with pointwise affordable peaks and absorbing overflow.
Typed derivatives preserve join, and all observations combine by
disjunction in the upward cost polarity.

[`FixedCapGraded`](FixedCapGraded.lean) checks the soundness of finite
same-view join rewrite traces over supplied generator obligations.
Every generator used in a derivative trace supplies the remaining
depth. Directed covers compile to join-context rewrites at the same
depth. Example tables include a genuine cyclic certificate, a depth-two
separator when derivative depth is weakened, and a hypothetical local
hit without a corresponding root route.

### Preserving endpoint observations under a larger menu

[`IndependentFreeExtension`](IndependentFreeExtension.lean) erases
independent zero-fee operations into leaf-decorated old clients. A
linked run selects an actual frame row and keeps that row's successor.
Boolean markers recover each reachable decoration, including a frame
source ending. The same initial frame preserves every old extensional
merge under the typed product menu. A free operation reading a hidden
old bit can separate such roots.

[`LinkTariffEnvelope`](LinkTariffEnvelope.lean) compares surcharge
envelopes for a halt-only old boundary. The minimum and isolated upper
probes suffice when those probe vectors are realized and the advertised
interval bounds every admitted vector on reachable replies. The checker
computes the baselines once and tests each unequal coefficient
against their common headroom. [`LinkTariffLimits`](LinkTariffLimits.lean)
proves sharp headroom bounds and a hereditary isolation rule. The ceiling
calculator requires both zero-surcharge coefficients to fit the baseline.
[`LinkTariffRuns`](LinkTariffRuns.lean) connects those envelopes to
actual ending support and spend. It requires attained row maxima, a
fixed suffix cost and verdict on each reachable reply, and matching
reply and source-reason support. A mixed return and source exit exercise
the observation theorem at the exact budget threshold. The other typed
controls show two individually safe links separating the roots when combined.

[`LinkProviderExamples`](LinkProviderExamples.lean) preserves each
isolated port's full client observations under separate mode relations.
Calling both ports through one persistent provider has opposite Boolean
verdicts at the same attained spend. The separator rules out either
direction of row matching in the joint grammar.

### Finite observations of fresh names

[`BoundedNameTransport`](BoundedNameTransport.lean) uses a finite vacancy
and equality code for the entire retained layout. Equal codes give a
bijection between the retained supports. A fresh binder extends that graph
before writeback. The same graph then restricts to surviving names. A
supply larger than the layout width always admits a fresh name.

[`FreshHistoryErasure`](FreshHistoryErasure.lean) transports actual priced
rows between independently supplied names under exact schema soundness and
realization. It compares different finite issuance histories without placing
those histories in the key. A finite observer supply with one spare name
also realizes each actual row. An increasing counter and an observer-fresh
allocator that alternates two names agree through every finite client in
the checked control. A finite family of views with finite summaries has a
finite tagged key space. Source observations require a complete retained layout.

[`PairedRowImmediateObservation`](PairedRowImmediateObservation.lean) keeps
the shared maximum fee of all immediate rows in place of a separate terminal
maximum. A continuing cost witness has a complete execution and nonnegative
remaining fees. The source-reason witness is checked separately. The
examples cover a masked terminal fee and a fee above the continuing bound.

[`RecoverableHistoryObstruction`](RecoverableHistoryObstruction.lean) gives
two actual-row obstructions to finite exact reuse. One private FIFO can
outgrow every finite quotient with one invocation and one overwritten result
slot. For lengths `k < m`, the minimum separator uses `k + 2` commands
and the supplied separator pays `k + 1` on both roots. An independent
probe charging an unbounded private scalar separates roots with no names.

### Exact typed priced replay

[`PricedWordSummary`](PricedWordSummary.lean) composes attained returning
peaks, exposure across every alternative of every issued command, and
exact source reasons for a typed word. Each edge indexes attained fees
directly from its actual rows. Composition follows only present returns
and retains each target's attained maximum. It also preserves exposure
and reasons from attempts that never return. Replay supports binary
repetition of same-view words, keeps the expanded command count, and
starts from the supplied roots. A final no-reply probe contributes one
command.

### Compressed separator minima

[`ReplayAffineLowerBound`](ReplayAffineLowerBound.lean) checks threshold
agreement at the same lap count on both roots. It derives the recurring
exposure from an exact scaled return at each root. The delayed-period
theorems compose the supplied lap for a complete block. They use exact
delayed shifts at both roots, warmup agreement, and pointwise evidence for
every admitted residue.
[`PricedLapInterpretation`](PricedLapInterpretation.lean) connects the
one-lap checks to executable summaries of actual priced rows. It prepares
each output vector once before using it in later laps or cutoff checks.
The scaled-return check visits the attained supports of both summaries.

[`SingleCycleQueryCoverage`](SingleCycleQueryCoverage.lean) proves coverage
of every typed query from a finite suffix family closed on declared reply
edges modulo a full lap. Same-target parallel labels count separately.
Checked upper replay and checked agreement through the preceding depth
give a minimum for all finite typed clients. The caller supplies lower
evidence for each admitted local probe. The executable lower check works
one tail at a time. Depth zero needs only replay.
The fee-one loop examples prove minima two and `2^256 + 123` with the same
checker. Complete tables and the coverage proof are inputs.

### Structural signed closure

[`SignedCoverCertificate`](SignedCoverCertificate.lean) checks a conjunction
of nonempty positive and negative covers directly against the priced table.
At each active view every command is blocked by a terminal or pending source,
transfers every cover to one declared reply, or lets the actual negative
route select the covered reply. Acceptance proves root membership and
closure under all affordable signed rules at any cap. Inactive views have
no members. The examples check the route-dependent case against every fixed
reply, reject missing row evidence, and exhibit four distinct minimal goals.
Compiled routed checks verify positive transfer once per distinct reply and
negative membership once per distinct actual tagged target. Kernel reduction
with `by decide` checks each continuing row. Lean proves the two checks equal.

### Exact normalized peak profiles

[`NormalizedRowPeaks`](NormalizedRowPeaks.lean) splits attained maxima
into an explicit support profile and one common offset. At a supported
state the profile records the difference from the minimum. Affordability
uses every actual row, including terminals and unselected replies. In
compiled evaluation each reply indexes attained arrival maxima once,
then reuses the index to form its offset and normalized lookup. Empty support
has canonical offset zero. At most one target per source and reply
preserves singleton support even when multiple fees reach that target.
[`NormalizedSignedRules`](NormalizedSignedRules.lean) preserves the same
typed client across a uniform translation of peaks and cap. It replays
an actual signed rule at any affordable offset with its original routing
and proves the translated profile is the actual child at each tag.

### Ranked weighted derivations

[`WeightedFiniteDerivation`](WeightedFiniteDerivation.lean) computes exact
least requirements for a supplied finite weighted rule system. Rule
alternatives are existential, premise positions are universal and retain
their own nonnegative increments. Values descend from infinity in cached
layers and settle within the number of controls. A universal lower check
and ranked selected rules certify each finite optimum and construct a typed
finite tree. Rank may order by value and then by the first final round.
The indexed `computed` lookup retains the completed values for reuse.
The examples reject first-round-only rank and finite fixed points on pure
cycles, and exercise distinct weights on two positions for a shared child.

[`NormalizedSignedGame`](NormalizedSignedGame.lean) relates that finite-tree
optimum to fitting typed clients on a supplied successor-closed profile
graph. The graph certifies a complete catalog of actual rules at offset
zero and the exact signed child for every declared tag. Prepare the catalog
once with the finite index. Each action's arrival index supplies its cached
edge array in declaration order, including repeated positions. An accepted packet
either excludes every fitting client at the requested legal offset or
builds a typed client from its ranked choices. The client uses the checked
rank bound to keep branch reconstruction lazy. Preparation folds attained
target maxima to per-reply minima and caches the first declared position
of each tag. The positional array retains duplicates. The examples cover
distinct weights at a shared control and ranked replay at an empty-support
reply of a sparse action.

### Exact weighted handoffs and feedback

[`OpenWeightedDerivation`](OpenWeightedDerivation.lean) cuts finite
weighted derivations at mandatory typed handoffs and glues the original
subtrees back. The cut retains the complete listed rule and every child
position. A complete entry can bind to a distinct suffix control type.
Substituting that control's exact demand preserves the finite optimum and
cap feasibility, including prior exposure. An accepted ranked suffix
certificate constructs a linked tree at exactly the quoted cost.

For feedback, opening at a declared entry executes one actual entry rule
before closing the next boundary. The finite optimum is the greatest
fixed point of the resulting demand operator. Iterating from infinity
converges within the number of declared controls. Accepted certificates
of the original grammar retain finite ranked witnesses. The examples
exclude coordinates taken from different rules, dropped terminal exposure,
deduplicated positions, boundary shortcut halts and a spurious zero
fixed point. Applying these theorems to an open table requires that its
listed rules and port binding model the actual shared branches.

### Shared callbacks with different caps

[`SharedCallbackCredit`](SharedCallbackCredit.lean) rebases each legal
absolute history to remaining credit indexed by the complete continuation
state. Absence contributes infinite credit. A common typed callback fits
two entries exactly when it fits the union of their signed obligations
and the pointwise minimum of their credits. With both command invocations
admitted, checking merged child credit is equivalent to checking every
actual arrival against merged parent credit. The examples exercise
different caps, repeated arrivals at unequal fees, and a sign conflict
that prevents sharing two individually fitting callbacks.

### Prefix budgets under typed transport

[`PricedClientTransport`](PricedClientTransport.lean) relates supplied
finite clients using one declared reply equivalence at each paired command.
Every actual priced row has a matched row in both directions. Delivered
rows relate their exact successor states. Stopped rows preserve
classification and account for their stopped fees. A prefix witness
retains the matched rows of the path. Balanced spends preserve and reflect
the comparison at live and stopped ceilings, including the empty prefix.

Fitting transfers with separate two-way coverage of positive obligations,
negative obligations, and budget histories. Under a scalar cap, totality
and nonnegative fees recover the existing signed `Goal.Fits`. The
examples exercise renaming in a typed return, a missing reverse goal,
and equal final fees with distinct intermediate spend.

### All-cap comparison by a paired span

[`AllCapPairedSpan`](AllCapPairedSpan.lean) checks a supplied common
typed grammar and pairs of generators. It uses max-plus coefficients for
active peaks and exposure, with a separate Boolean check for support
and terminal reasons. Each declared reply advances both spans along an
exact priced edge. The root checks retain historical exposure and reasons.
Accepted certificates imply agreement for every cap and every finite
typed client. [`ClasswiseAllCap`](ClasswiseAllCap.lean) gives an exact
finite coefficient condition for equal class maxima, including absence. The checker indexes actual
tagged arrivals once per command and shares the full-row exposure and
stopped observations across replies. It evaluates sparse coefficient
columns and indexes root endpoint maxima. The checker accepts a
hashing capability for each actual reply type. Current reason probes
compare their historical coordinates directly. Final reason probes and
reply derivatives share a stopped-source index. Each root indexes its
historical reason membership once. Compiled registry deduplication
preserves first occurrence order by a proved rewrite. Numeric exposure and
values for emitted reasons are evaluated once per command and generator
pair. Final probes and reply derivatives reuse those values. Derivatives
read historical bits directly for other reasons. The examples check
two populated replies into different views and a command with one
emitted label and 4,096 historical labels. Root and derivative comparisons
decode each coefficient row once and reuse its nonzero terms across
both sides and all tested coordinates. Tests include an identity
derivative over 512 generators and exact prior exposure with empty roots. Return
observations read the stored buckets directly. Historical truth and
empty generator families short-circuit their checks. The compiled
registry streams labels in the kernel specification's first-occurrence order.

[`AllCapWeightedEmbedding`](AllCapWeightedEmbedding.lean) embeds finite
signed max-plus series into actual typed priced rows using common
nonnegative shifts and an attained exposure mask. A final common tick
separates unequal scores at an explicit cap. The proof treats absent
paths and supplies a signed-unit comparison with fees at most two.
Applying published undecidability results requires their external
premises on the input automata.

### Finite routing refutations

[`FiniteRoutingRefutation`](FiniteRoutingRefutation.lean) checks a tree
over a finite product of ordered source domains. A leaf certifies that its
blocker keys are already forced. A split covers each declared position once,
and a branch can stop before choosing every source. The compiled checker
prepares domains and blockers, walks by position, and carries source marks
and known targets in persistent trees. Target equality resolves hash
collisions. An empty source domain yields a single zero-branch split.
The compiled checker and producer use explicit stacks of pending branches.
The producer carries selected targets and builds the same ordered evidence
with the same first matching blocker. Controls cover compact leaves, a late
empty domain, repeated sources, and wide and deep traversal.

## Typed handoffs under feedback

[`FeedbackHandoff`](FeedbackHandoff.lean) uses one policy for all private
entrances compatible with a public controller memory. A completed visit pairs
its actual entrance and reached exit with each wired observation and successor.
`posterior_iff_path` identifies the exact posterior after a delivered word with
the endpoints of compatible rooted paths. `VisitSafe` checks the entrance,
all reached private cuts, and enabledness and safety of every actual transfer.

An `EnvelopeCertificate` covers the roots and uses one admitted, enforceable
filter per public memory. Every compatible accepted exit at each enclosed
entrance must transfer safely into the envelope for that delivery. The
replacement separately proves that its actual exit pairs respect that
compatibility relation. This can use a strict subset of the safe target and
can cover states reached only by replacement.
`safeFrom_of_enforces` checks a supplied public selector.
`transport_safety` uses joint signature inclusion to prove that such a
selector exists. Both check every finite prefix across arbitrarily many visits.

`stronger_filter_iff_universal` characterizes transfer through one obligation
to all modules in the abstract frame-compatible class, for downward-closed
targets on complete paired responses. The converse instantiates a module
whose policies select measured filters and whose adverse outcomes include
every compatible accepted exit. It also permits safe private nonexit. Applying
necessity to a concrete class requires that this response behavior be expressible
there and that a legal context can force the obligation.

[`FeedbackHandoffExamples`](FeedbackHandoffExamples.lean) checks a parity
relation that survives two deliveries. All pairwise projections and conditional
marginals agree between the modules. The generic posterior retains the joint
register pair through Publish, whose observation delivers only the tag.
Independent choices of tag producer and register owner fabricate an impossible
pair. Using the tag as the guess wins in the original. Every replacement selector has
a compatible private failure after the same two deliveries. Every hidden
singleton has a safe continuation. A separate three-frame fixture admits a
common choice for every pair and has no common choice for the full view.
A recurrent stamped reply uses a strictly stronger
realizable filter than its inexpressible full safe target and covers a successor
introduced by replacement. A passing exit can still be incompatible with the
current frame. The stamped control checks that distinction and verifies the
actual constant selector. Two rooted controls reject an otherwise safe
handoff with no transfer row, and a handoff with one safe and one unsafe
transfer giving the same observation.

This serial fragment assumes a single public selector, admissible private
policies, and complete post-handoff transfer segments that reach a further
delivery. The wired safety predicate must account for every cut of each
segment. Private terminals and nonexit use the single-handoff safety convention.
Completion, native correspondence, and executable policy synthesis require
separate evidence. Both leaves are opt-in through specific imports and built
by the default transition target.

## Dependency boundary

`ObservationGame` represents each belief and each action's responses by finite
lists. Both `WinningWithin` and `checkBelief` use a nonempty belief whose states
all agree with the supplied current observation. A selected action must be legal
in every member. The exact successor list is filtered by each received
observation, which indexes the corresponding child judgment. The bound counts
arena actions. `exists_checkBelief_iff` equates a bounded win with existence of a
passing controller. The executable check takes a supplied controller. Native
allocator responses and resource effects require their own correspondence.

`ObservationCoding` builds lookup tables from finite support rows and a supplied
code assignment. On the supplied rows, a decoder exists precisely when the
code separates every conflicting observation. A local update exists precisely
when equal old symbols and supplied inputs require the same new symbol.
`Lifecycle.implements_iff` combines these conditions with consistency at issuance.
`Machine.run` feeds the supplied phase and input at each step to the update
table. A returned symbol alone does not establish feasibility.
`Correct.run_answers` proves the required reply from a correct machine, an
admitted start, a feasible finite `Path`, and a supported query at its endpoint.
The leaf imports only `Std` and remains opt-in, as do its examples.
The future-pair example needs three symbols although each delayed pair
contains only two histories. A separate two-phase example admits two
symbols at either cut alone and needs three through an uninformative update.

[`ObservationCover`](ObservationCover.lean) lets a semantic cut belong to
several symbol blocks. A fixed updater result must cover every supported
successor for the same phase, symbol, and supplied input. The path theorem
relates this closure condition to correctness of all feasible paths.
Constructing a machine materializes its decoder table once. Each query
looks up its phase, symbol, side input, and selector in that table. The
checker validates a supplied certificate against the listed rows.
With a supplied enumeration of the symbols, every path-correct machine
admits an accepted certificate for its reached cut and symbol pairs. Source
correspondence must establish the declared path and query support before a
certificate can be used for concrete execution.
The [examples](ObservationCoverExamples.lean) attain two symbols with
overlapping blocks and require three for any fixed assignment in the same
three-state lifecycle. A separate control rejects a common delivered input
whose hidden successors require different answers.

Transition modules may import Lean, Mathlib, their own specific modules and
the four canonical legacy transition foundations: `Spine`, `SpineOutcomes`,
`SpineRelabel` and `SpineProgress`. Those legacy foundations cannot import
this subject or any process syntax. The import verifier checks both sides,
including intermediate imports. Process consumers may use this subject;
runtime correspondence belongs under `Minerva.Verification`.

The default `MinervaTransition` Lake target builds every module in the subject. The public
`Minerva.Transition` umbrella imports only `Composition` directly, which retains
`Matching` transitively; use a specific leaf for internal dependencies. The
generic definitions are independent of the process calculus and extracted carriers.
Selectors may inspect each full recorded concrete step. Infinite lifting is
opt-in through its specific leaf, with explicit productivity. Guarded productivity
is opt-in through its own leaf and retains its declared all-step rank premise.
Infinite composition is opt-in through its leaf, with both stages applied to the
same recorded intermediate execution and matching initialization.
Open languages, exactness, the adapter model, its quotients, the cutoff statements,
the hard family, its proofs and its source, and case splits over partial samples are
opt-in through `OpenLanguage`, `Exactness`, `Adapter`, `AdapterQuotient`,
`AdapterCutoff`, `AdapterHard`, `AdapterForcing`, `AdapterWitness`, `AdapterLeast`,
`AdapterClock`, `AdapterSource`, `AdapterHardExamples`, `AdapterPeriodic`,
`AdapterPeriodicExamples`, `AdapterSample`, `AdapterSampleExamples`, `AdapterSampleDiameter`,
`AdapterSampleCoding`, `AdapterSampleSplitSize` and `AdapterSampleGap`. Ranked projection, word
testing and
comparison graphs are opt-in through `RankedProjection`, `WordTesting`, `ComparisonGraph` and
`ComparisonGraphExamples`. Observation games are opt-in through `ObservationGame`.

`PathCutFeasibility` builds exact reachable intervals for ordered cuts on a
fixed-length occurrence word. Upper bounds on nonnegative prefix-weight
differences give monotone horizons. The forward pass finds the supported
intervals and the backward pass returns the componentwise greatest feasible
tuple. Unary intervals and adjacent limits pull back along monotone cut maps.
The separate examples cover crossed pins, a later budget forcing a later
predecessor, and a shared suffix whose two predecessors require different
intermediate cuts. Both modules are opt-in.

`CheckpointReplay` evaluates one deterministic run with state-dependent
nonnegative costs. Append composes through the reached state, and inherited
trim replay starts at the original left checkpoint with costs relative to
that boundary. The exact prefix costs supply existing budget horizons.
The controls separate a fresh entry from an inherited one and show that
equal exit states and totals can hide an earlier checkpoint.

`CheckpointDescent` characterizes fixed-run coordinate reads on attained
image cuts. Local agreement across erased occurrences is equivalent to
constancy on each exact fibre and to a unique reader there. A second stage
must respect those reads on the attained intermediate coordinates that it
merges. The controls include equal endpoint transfers with an observable
erased toggle, and a second erasure after a sound first-stage read.

`QualifiedPathCuts` keeps exact finite unary domains with the same monotone
horizons. Its greatest-predecessor recurrence checks every supported prefix
and reconstructs the coordinatewise greatest complete tuple. Both endpoint
pins are intersected even at degree zero. The reference scans the previous
support for each next candidate. A dependence on previous selections that
breaks horizon monotonicity needs different inference. The new leaves and
their examples are opt-in.

This does not establish implementability from public observations,
uniformity across hidden strategies, horizontal shared-resource composition,
provider response, or native execution correspondence. Migrating the existing legacy
foundations remains a separate ownership change.

From `proofs/`:

```sh
./verify-lean.sh MinervaTransition
```
