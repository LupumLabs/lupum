# Process semantics

This library owns process syntax, communication, and process-specific laws.
It is independent of Rust extraction and Issy's proof notation. Its first model
is a closed finite synchronous calculus with scoped name passing. It also owns
accepted sequential passage between invocation protocols.

`Atomic.Gather` isolates the exact participants of one atomic rendezvous.
Injective role channels preserve multiplicity. It is independent of the scoped
calculus and does not make its binary communications atomic. See
[`Atomic/README.md`](Atomic/README.md) for the intentionally limited kernel.

`Packet` owns finite lexical stable-data and affine-resource formation. Mixed
packets retain the actual witness and associated resource, including nested
packets and one-shot owned-value suspensions. Recursive occurrence multisets
and nominal-name uniqueness account for captured owners. The generated
descriptor adapter belongs in `Minerva.Verification.DescPacket`; its exact
store views and lease validity remain separate from source metadata. See
[`Packet/README.md`](Packet/README.md) for the scope and dependency boundary.

`Deadlock.EntrySelection` reduces reachability in a sorted DAG to deadlock of three lock
threads (Q449): `deadEnd_iff_reaches` and `stuck_iff_reaches` in its `Main` say that the
entry-selection maze reaches a dead end, and the lock program that realizes it a stuck
state, iff the last node is reachable. Without the shift of its last band the table
reaches no dead end, and it reaches a goal vector, on the lock words at its block boundary,
iff the last node is reachable (`Unshifted`). The lock words have polynomial length and lock
count (`Size`), and at band spacing ten the equivalence fails (`Spacing`). Through the time
expansion of an arbitrary digraph, `stuck_iff_path` reads the reduction on plain
reachability (`Layering`); `LayeringPad` lists every potential link of that expansion once,
so that its k-th pair is arithmetic in k (O166). See
[`Deadlock/EntrySelection/README.md`](Deadlock/EntrySelection/README.md) for its 30 modules.

`Deadlock.Clock` simulates a nondecreasing counter machine with `k` counters by a clock and one
lock thread per counter (Q480, the REACH half): `cReach_goal_iff` and `gReach_goal_iff` in its
`Main` say that the maze `table n cs` reaches `goal n cs`, and its lock program the block
boundaries of that vector, iff the machine accepts. So reaching a supplied position vector of
`K` straight-line lock threads, parameterized by `K`, is at least as hard as Accepting NNCCM,
which is XNLP-complete (cited; the computability of the map stays on paper). `Wait` adds that a
state whose waits decrease a rank is no dead end. `Few` covers the table by 35 products per pair
of threads, so the same holds for lock words over `35 (k + 1)²` locks. Under an ordering
discipline on the acquires, the lock program of a product maze reaches a stuck state iff the
maze reaches a dead end (`RealizeStuck`), and a product cover that excludes every wall of a maze
and no pair on its reachable vectors keeps its dead ends (`CoverStuck`). See
[`Deadlock/Clock/README.md`](Deadlock/Clock/README.md) for its 15 modules.

`Deadlock.Token` turns the clock into a reduction to deadlock (Q480, the STUCK half). A token
thread carries the number of checks passed as its lead over the clock, and a counter thread that
stands in the box of a rule stops it. The vector `target n cs` is the only dead end of
`Token.table n cs` among the vectors with no excluded pair (`live`), and it is reached iff the
machine accepts, so `stuck_iff_accepts` in its `Main` says that the lock program reaches a stuck
state iff the machine accepts. Deciding whether `K` straight-line lock threads can reach a stuck
state, parameterized by `K`, is therefore at least as hard as Accepting NNCCM (cited; the
computability of the map stays on paper). `Deadlock.RoundRobin` restates the round lemmas of
`Clock.Word` and `Clock.Complete` for any maze whose words repeat one round. See
[`Deadlock/Token/README.md`](Deadlock/Token/README.md) for its 16 modules.

`Cubes` reads runs up to exchange in a vector system, a legality predicate on position vectors
(Q498, Q513). From Droste's forward cube axiom alone, `I2_of_forward` in its `Count` says that
the classes of runs to a target are counted by the alternating sum over the legal cubes below it
(Q513 (a)), and `Forward` and `Count` add right cancellation, the upward diamond and meets of
prefix classes; `I3_of_forward` in `Least` gives the least-run test. Three one-step boxes refute
the top-filling axiom: it gives neither the forward axiom, nor `I1`, `I3` or the count
(`Exhibits`); four collinear points satisfy the forward axiom without cones (`Collinear`). With
three threads the top-filling axiom does give the count (Q513 (b)): `I2_of_cubeAxiom_three` in
`Three`, by reading classes from their first steps (`FirstStep`), counting at the source
(`StartCount`) and transposing to the target (`Transpose`). With every pair graph of first steps
chordal (`Chordal`) it gives the count for any number of threads: `I2_of_chordal` in
`ChordalAll`, through `ChordalStep` and `ChordalCount`; and the count holds class by class at the
target (`I2Local_of_chordal` in `Fine`, by inversion over the classes below a target). Two
classes with a common extension have a least one when every pair graph is moreover a block graph
(`hasJoins_of_block` in `JoinsAtoms`, `Joins`), so always with three threads, and under the
forward axiom (`hasJoins_of_forward` in `JoinsGrid`); not with chordal pair graphs alone, on a
box whose pair graph at the origin is a diamond (`JoinsExhibit`). A table of the count recursion counts classes wherever the count holds
(`Euler`), and a pair graph is chordal iff it has a perfect elimination order (`Dirac`).
Semaphore programs with at most two waiters per semaphore satisfy the top-filling axiom
(`Semaphores`). For any system, classes and reachability factor over a cut thread (`Split`). A
search that selects a source set after every selected run keeps every class of maximal runs, so
it reaches every dead vector (`Reduce`), and closed thread sets are a static test for semaphore
programs (`ReduceSem`, `ReduceExhibit`). A system determined by pairs satisfies both of Droste's
cube axioms and the top-filling axiom (`PairSys`). The pairwise systems of `Deadlock.RunClasses`
are an instance in content; no bridge theorem is proved for them. Lock programs are bridged by
`Deadlock.LockSys`. The subtree imports Mathlib only. See [`Cubes/README.md`](Cubes/README.md)
for its 29 modules and the statements left open.

```lean
import Minerva.Process.Scoped.Offers
```

Declarations use `Minerva.Process.Scoped`. `Minerva.Process` exports the calculus
and its laws; examples are checked by the `MinervaProcess` build target without
being imported by the public roots. `Minerva` does not implicitly import this
library. Both targets share the existing `Minerva` source directory.

| Module under `Minerva.Process.Scoped` | Responsibility |
| --- | --- |
| `Basic` | Scope-indexed syntax, environments, active closures, reduction, rank |
| `Support` | Known names, allocation, and preserved scope |
| `Guards` | Syntactic guards and their uniqueness |
| `Handoff` | Complete reduction classification and exact payload custody for a closed finite relay |
| `AcknowledgedHandoff` | Received-name acknowledgement after one work occurrence, with complete step and prefix classification |
| `AcknowledgedHandoffExamples` | Shared-name enabling, allocated foreign-name blockage, missing receiver and retained final name |
| `SerialAcknowledgedHandoff` | One closed source with two guarded received-name acknowledgements and exact raw-prefix classification |
| `SerialAcknowledgedHandoffExamples` | Second-contact eligibility, retired first occurrences, retained outputs and finite completion |
| `SerialAcknowledgedFlow` | Checked singleton origin envelopes for every lawful serial name assignment |
| `SerialAcknowledgedFlowExamples` | Sparse reordered names, actual crossing bounds and retained blocked outputs |
| `HandoffIsolation` | All-path custody with an independently evolving private frame |
| `Interleaving` | Component-tagged paths with exact erasure and ordered component projections |
| `Zipper` | Complete component/peer decomposition with shared allocation and actual cross payloads |
| `ZipperExamples` | Both local and cross directions, continuation allocation, differing payloads and terminality |
| `Assembly` | Declared public binders, complete private freshness, exact closed source and zipper initialization |
| `AssemblyExamples` | Binder order, dormant collisions, shared inventory, source knowledge and cross payload scope |
| `AssemblyInstantiation` | Canonical public instantiation, aliasing parameter maps, same-event paths and independent knowledge |
| `AssemblyInstantiationExamples` | Different arities, private return payloads, unused public entries and normalization limits |
| `CompletionAdmission` | Finite checked protected subjects, designated occurrence association and arbitrary received names |
| `CompletionSafety` | Exposure and all raw-step preservation, including exact completion pair classification |
| `CompletionSemantics` | Resolved-offer subject roles at every raw reachable state, independently of syntax checking |
| `CompletionLedger` | Occurrence budgets and semantic rendezvous accounting, with conservative-checker adapters |
| `CompletionExamples` | Identity copying, aliasing and association-swap refusals, competing branches and guarded nonprogress |
| `CompletionFlowAdmission` | Finite source-bound origin envelopes, exact table domains and reflected admission |
| `CompletionFlowSafety` | Actual payload membership and subject safety preserved by every raw matching pair |
| `CompletionFlowCommunication` | Checked bounds on actual send and receive metadata under every cut partition |
| `CompletionFlowExamples` | Received-name serial admission, protected extrusion, competing payloads and malformed certificate refusals |
| `CompletionFlowDiagnosticEvidence` | Typed failures bound to the actual source, profile, envelope, occurrences and finite candidates |
| `CompletionFlowValidation` | Deterministic reflected validation and checked admission retaining the supplied envelope |
| `CompletionFlowValidationExamples` | Exact diagnostic results, empty bounds, unused rows, current roles and original serial admission |
| `ZipperSubstitution` | Partitioned strong bisimulation preserving event direction, subject, payload and allocation |
| `Isolation` | Preserved name separation, exact step decomposition and independent-product bisimulation |
| `IsolationExamples` | Component knowledge, dormant collisions, repeated labels and interleaved allocation |
| `Concurrency` | Separated consumers and constructive local squares |
| `InputFrame` | Exact reduction inversion for one control prefix among dormant inputs |
| `CoordinationGraph` | Ranked finite graphs, one-shot control stages and preserved server availability |
| `CoordinationEncoding` | Closed binary processes with private entry and race channels |
| `CoordinationSource` | Unique prefix identities, fresh restrictions and canonical source admission |
| `CoordinationCorrespondence` | Exact step and finite-path correspondence with the emitted process |
| `CoordinationRefinement` | Graph projection, path realization, terminal adequacy and bounded administration |
| `CoordinationInterpretation` | Witnessed graph edges in an existing LTS, marker projection and realization |
| `CoordinationCompleteness` | Exact outgoing coverage, path lifting, terminality and represented-root persistence |
| `CoordinationCompletenessExamples` | Truncated live terminal, independent square with distinct words and blocked peer |
| `CoordinationExamples` | Merged destinations, parallel edges, losing receivers and terminal residual syntax |
| `Offers` | Exact current readiness and its parallel composition law |
| `Renaming` | Bijective origin renaming preserves steps, paths, and source initialization |
| `RenamingExamples` | Renamed extrusion, exact payload identity, and allocation history |
| `Substitution` | Capture-avoiding index substitution and structural bisimulation |
| `SubstitutionOffers` | Exact offers and readiness under the structural relation |
| `SubstitutionExamples` | Binder capture, aliasing, extrusion, and actual input continuations |
| `Examples` | Name extrusion, guarded partners, and readiness counterexamples |

`Offers` computes the current silent, output, and input offers of the
existing finite synchronous calculus. Resolved origins distinguish channels;
guarded continuations remain hidden. Its three-way readiness result is exact:
finished means no active closures, enabled means a reduction exists, and blocked
means active work with no reduction. No schedules are enumerated.

`Handoff` admits a closed two-communication relay with distinct channel and owner
origins. Every reduction is classified; every reachable state has exactly one
carrying output, and each communication retires its sending offer. The collected
state is blocked while retaining its owner offer. These are properties of this
source shape, not an affine type system or an arbitrary-context theorem.

`AcknowledgedHandoff` reuses the relay's channel/owner names and the canonical
zipper cut. The sender offers its owner name, then waits on its captured expected
owner. The receiver performs one silent work occurrence and acknowledges using
its actual input-bound name as both subject and payload. Every partitioned step
and raw path is classified, including all unfinished prefixes. A foreign received
name can be allocated and known while acknowledgement remains blocked. Complete
closed states are enabled until acknowledgement; the returned name then remains
in a blocked output, so designated completion differs from finished readiness.
The core and examples are opt-in. The generated writer association belongs in
`Minerva.Verification`; this protocol supplies no native authority or resource
effect.

`SerialAcknowledgedHandoff` places two contacts in one admitted finite source.
The second sender and listener are dormant continuations until the first
acknowledgement. Both receivers acknowledge on the name actually received. The
first retained owner output survives while the second contact proceeds, and the
complete four-origin allocation history remains present. Exact step and prefix
classification covers every raw reduction of this source; it does not insert a
permission check into the reduction rule. The final two retained outputs are
blocked, rather than finished or discharged.

This is source-shape admission, distinct from `Completion.Valid`: that
conservative judgment checks arbitrary received subjects in dormant syntax and
rejects these received-name acknowledgements. The checker remains unchanged.
Its public `completionPorts` protects the two channels with their designated
sender/listener pairs. Every reachable cut satisfies the separate semantic
subject contract, so exact rendezvous and occurrence budgets apply despite
checker rejection. Owner origins are not protected by this profile: each owner
has both an ACK output and a retained output, which violates a single-producer
assignment. The source's authored continuations supply its second contact; no
transition resets the terminal cut of `AcknowledgedHandoff`. The core and
examples are opt-in, with generated writer correspondence in
`Minerva.Verification`. This bounded instance supplies neither an open-world
authority discipline nor an unbounded recurring execution.

`Isolation` admits a pair of states with componentwise known names and disjoint
origin inventories, including dormant restrictions. Every merged step belongs
wholly to one component, and the other remains unchanged. Isolation is preserved;
the relation is a strong bisimulation with the independent product. Finite paths
decompose and terminality factors into the two components' terminality under
these assumptions. Merged knowledge alone is insufficient.

`HandoffIsolation` preserves the relay's single carrying output through every
interleaving with such a frame, including allocations inside dormant frame
continuations. The frame may evolve but cannot know the relay's owner origin.
This is a private-context result; a cooperating receiver sharing a relay name
requires a different interface condition. Action labels may coincide across
isolated components. The product-path witness records component membership;
raw-label decoding alone cannot project an arbitrary merged execution to custody.

`CoordinationGraph.Graph` admits a finite graph with a chosen initial vertex and
a strictly decreasing rank on every edge. Vertices describe complete closed
coordination states, including the finite environment. Each vertex has a private
entry channel and race channel. One control output races against the vertex's
outgoing receivers; the selected receiver exposes a silent edge marker and then
the successor entry output. Terminal servers expose no further control token.
Different edges keep distinct marker identities even when their endpoints or
external labels coincide.

`CoordinationSource.source` constructs the existing `Scoped.Source`, proving
prefix and origin uniqueness. `CoordinationCorrespondence.step_iff` classifies
every physical reduction exactly, and `run_iff` retains the complete receiver
pool and allocation history along every finite execution. A decreasing graph
rank keeps lower-ranked entry servers available. Consumed entry servers therefore
cannot strand an admitted graph path, including paths through a merged destination.

`CoordinationRefinement.run_project` erases rendezvous administration and maps
each marked prefix to its graph edge. `realize` constructs a physical execution
for every graph path, with exactly `1 + 3L` reductions for a path of length `L`.
At most two consecutive reductions can occur without a graph marker.
`selected_race_quiet` excludes any later consumption of a receiver on a selected
vertex's race channel. Terminal physical states designate terminal graph
vertices, and every graph path to a terminal vertex has a terminal realization.
Dormant entry servers and losing receivers may remain, so terminality does not
mean `finished` readiness.

`CoordinationGraph.Interpretation` assigns each graph vertex a state
of an existing transition system and each edge a witnessed step between those
states. Its three guarded laws project graph and physical process paths to that
same semantic path and realize every admitted graph path. This replaces the
former Petri-specific carrier and generic laws in `Verification.PetriCoordination`;
there is no old-path forwarder. Petri and lifecycle verification instantiate this
one carrier. The interpretation does not require every semantic successor to be
in the graph, so graph terminality alone cannot establish semantic completion.
A lifecycle return requires an explicit returned endpoint and its final body call.

`CoordinationGraph.Interpretation.OutgoingComplete` requires every semantic successor
of every represented vertex to have an edge with the exact event and endpoint.
It lifts complete finite event words and makes graph terminality equivalent to
semantic terminality. Reachability and persistence transport only from represented
roots; repeated state labels need not be injective. The controls include a sound
truncated graph whose terminal object is semantically live, a complete scoped
square with two distinct ordered words, and a blocked component preserved while
an isolated peer progresses. Decreasing ranks retain the graph's acyclic scope.

These results concern a finite closed coordination graph and its binary process.
The marker projection is specific to this encoder's unique identities. It is
neither an open compositional compiler nor a proof of branching equivalence to a
bare Petri net or preservation of independent concurrent steps. Dummy payloads
and guarded syntax carry no native owners or cleanup obligations. A native
operation-to-marker relation, escrow custody and returned restoration callbacks
belong in a separate verification adapter; this construction does not choose a
production admission or serialization policy.

`Interleaving` tags each independent step with its reducing component. Erasing
the tags recovers the complete original word; filtering them gives actual paths
of the two components, preserving order and multiplicity. Their lengths sum to
the original length. Every isolated merged path admits such a witness, and every
tagged path merges to a concrete execution. This is a relational construction,
not a decoder that infers provenance from equal action labels.

The general parallel law includes local reductions and cross-component matches.
Without isolation, two blocked components can enable one another, so terminality
cannot be composed by conjunction. The result assumes no external partner beyond the
state being classified; an open component's blockage is not a whole-program
deadlock claim.

`Zipper.Cut` retains separate component and peer closure multisets with one
shared allocation inventory. Events identify either side's local step or a
cross communication in either direction; cross events retain the actual
resolved subject and payload. Erasure preserves and reflects every scoped step
and finite word, without an isolation or protocol premise. Both continuations
are exposed by the existing communication rule, and their allocations enter the
single shared inventory. Matching remains equality of resolved subjects.

`Assembly.source` closes two open terms over the same declared finite public
interface using the existing restriction syntax and `Source`. Its `Valid`
judgment is exactly the resulting source's prefix and origin uniqueness:
public binders are injective, joint prefix identities and complete private
origins are unique, and public origins are disjoint from every private
restriction, including dormant ones. Public index zero is the innermost binder;
each declared public origin is allocated once even when unused. Both terms may
refer to the same public binder. Distinct binder indices cannot alias; repeated
references use the same index. Initial exposure equals the shared-inventory
zipper cut, and every raw finite word has exact partitioned event evidence.
Existing source knowledge and run invariants apply directly. This admission
adds no isolation, authority or native lifecycle premise.

`AssemblyInstantiation` permits different formal component and peer interfaces
to resolve through total index maps into the same canonical public interface.
The maps may identify parameters or omit declared public entries; each declared
entry remains allocated once. Capture-avoiding normalization preserves every
zipper event and finite word, with corresponding endpoints, exact payloads and
allocation history. It preserves admission inventories independently of the
chosen maps. Changing which actual origins are equal can change behavior and
is not a normalization theorem.

`Zipper.Cut.Corresponds`, defined in `ZipperSubstitution`, retains the two
partitions and the full cross-event metadata through strong bisimulation. Its
behavioral correspondence need not preserve knowledge of unused environment
entries. Canonical instantiation proves initial knowledge from the complete
public inventory and preserves it across raw paths separately. These results
provide a coordinate and identity boundary for later admitted contexts; they
do not provide affine authority or native primitive contracts.

`Completion.Valid` checks a finite profile assigning each protected origin its
unique producer and consumer occurrence. Admission checks both directions of
association: only those occurrences may use the origin, and they must use that
origin. Every dormant continuation is checked. Input-bound names denote any
origin, including protected ones, so unsupported use as a subject is refused.
Identities may still be copied as payloads and forwarded over ordinary subjects.
The checker is deliberately conservative; it infers no protocol guarantee about
an unknown received name. The empty profile imposes no subject restriction.

`CompletionSafety` proves exposure and preservation across every raw scoped
step and path. It inserts no new policy premise into raw communication.
Designated producers and consumers communicate together on their exact origin.
`CompletionSemantics` defines `Completion.State.SubjectSafe` over the subjects of every
current resolved offer, including blocked heads. Protected origins may occur
only at their designated output/input, and designated occurrences must use their
associated origin. `Source.SubjectSafe` quantifies this property over every raw
path from the same source. Current head safety alone is not preserved: a silent
step can expose an unsafe dormant continuation. The existing `Valid` judgment
implies the source-wide semantic property without changing its checker.

`Completion.Flow.Valid` supplies a separate sufficient admission route. Its
finite envelope bounds each input's received origins and each subject's possible
payloads. Every output contributes its payload bound for every possible subject;
every input includes those message bounds in its incoming bound. Every candidate
subject satisfies the unchanged polarized `AllowedSubject` predicate. All
dormant syntax contributes, including restrictions that have not been allocated
yet. Tables have exactly the source's input and origin domains, unique keys and
no foreign values. The existing injective role profile remains required.

`Flow.VerifiedEnvelope source ports` binds checked evidence to those exact
parameters. During a raw match the sender's actual payload belongs to the common
subject's message bound, then to the receiving input's bound. Closure environments
retain that membership and the checked dormant continuation. `Flow.Valid.subject_safe`
and `Flow.VerifiedEnvelope.subject_safe` derive the existing `Source.SubjectSafe`
contract for every raw path. The original serial source is accepted with both
acknowledgements still using received binders, while `Completion.check` continues
to reject it. Its two final retained outputs remain blocked.

`SerialAcknowledgedFlow` constructs that envelope for every lawful serial `Names`,
without numeric ordering assumptions. `valid`, `checked`, `validated` and `admitted`
prove the same source and ports are accepted; the admitted result retains the exact
constructed envelope. Each contact's channel and owner message bounds, and its
designated input bound, are the singleton containing that contact's owner.

`CompletionFlowCommunication` makes preservation usable at crossing events.
`VerifiedEnvelope.cut_safe` obtains checked closure bounds at any reached raw
endpoint under any partition. Its `send_bounds` and `receive_bounds` constrain
the actual output ID, input ID, subject and payload of every crossing step, keeping
the direction. The actual payload belongs to both the subject's message bound and
the receiver's input bound. No partner or serial phase is supplied to these laws.
Generated writer correspondence uses these bounds to associate actual handoff
metadata with the same whole receipt packet; admission grants no native invocation
or resource authority.

This route certifies the complete finite source. Adding a producer or listener
requires checking the resulting composition. Empty incoming bounds can certify
unreachable inputs in that closed system. The all-syntax envelope loses control
correlations and may reject a semantically safe source; acceptance is sufficient,
not equivalent, to reachable-offer safety. Protected identity may be transmitted
as data to an already designated occurrence without creating another role. No
native certificate parser, authority transfer or eventual communication is
asserted by this mathematical checker.

`Completion.Flow.Diagnostics.validate` explains rejection of the same finite
certificates. Success is equivalent to `Flow.Valid`; every error has refutation
evidence for the actual source, profile and envelope. Table errors distinguish
duplicate, missing and extra keys from foreign bound values. Profile errors name
the actual colliding slots or absent designated fields. Process errors name a
polarized occurrence, candidate subject and protected slot, or a failed
payload inclusion. They refute a sufficient static obligation; they do not
assert that an unsafe execution is reachable.

Validation checks incoming tables, message tables, profiles and syntax in that
order. Tables check duplicates, missing keys, extra keys and foreign values.
Their row scans retain supplied order; missing incoming keys follow source input
order, and missing message keys use ascending origin indices. Profiles check
origin, producer and consumer collisions in ascending slot-pair order, followed
by absent origins, producers and consumers in ascending slot order. Syntax
visits the left branch first and checks each communication head's subjects,
payload inclusions and continuation in that order. Subject candidates and
payload witnesses use ascending origin indices; subject conflicts check
unauthorized protected use before a designated-origin mismatch. Enumeration
sorts actual finite members and never scans the numeric range up to an origin.

`Diagnostics.admit` returns either that typed error or a `VerifiedEnvelope` with
proof that it retains the exact supplied envelope. The existing Boolean checker
and its accepted domain remain unchanged. The evidence, evaluator and controls
are separate leaves; the evaluator has no runtime, generated-model or safety
adapter dependency. This is an executable Lean contract, with no native Rust
parser, validator correspondence or resource-budget claim.

`Completion.OccurrencesPresent` records designated source membership.
Together with the canonical source's occurrence uniqueness, it gives the
frontier/suspended/retired budgets. Semantic source safety supplies exact pair
association and at-most-once rendezvous counts. Consumer membership additionally
relates collection to one rendezvous per port. Retired occurrences cannot replay
by the source's raw run invariants alone. Existing `Valid.*` statements remain
adapters to these laws. Capture-avoiding substitution still preserves and
reflects checking against the same resolved interface, including input binders.
Partitioned paths preserve checker-derived safety and independent name knowledge.

These are occurrence-level model guarantees. A guarded producer can remain
blocked forever in a terminal finite state, so admission does not imply
collection. No native handle, in-call custody, abandonment, exceptional residual
or affine packet formation is inferred from these results.

Terminality includes the two local readiness conditions and both directions of
cross matching. Each zipper step decreases the canonical scoped rank, so every
execution is finite; a finite execution may still finish blocked. These results
establish exact structural correspondence, independently of source uniqueness
and known-name premises. They do not establish an authority discipline or the
open contextual history/must-success refinement. Those require an admitted
world judgment preserving all raw reductions and the peer's usable resources.

`Renaming` establishes equivariance under a bijection of origins. Restrictions,
closure environments, and retained allocations change together; binding indices
and prefix identities remain fixed. Renaming preserves and reflects steps and
finite paths, and induces a strong bisimulation of the closed reduction system.
The communication proof preserves the sender's exact payload in the receiver's
extended environment. `Substitution` handles changes to binding indices
separately. Neither module establishes open observational equivalence or
correspondence with generated Rust.

`Process.substitute` maps `Fin n` variables into `Fin m`, lifting the map under
both restriction and input. The new binder stays at zero; substituted outer
variables shift by one. Identity, composition, prefix and restriction inventories
are preserved. Exposure of `p` under `env ∘ sub` is strongly bisimilar to exposure
of `p.substitute sub` under `env`. The map may identify variables because the
source environment already has those same aliases. Arbitrarily identifying
previously distinct origins can enable communication and is not covered.

`Process.Corresponds` compares existing syntax and environments, requiring equal
resolved subjects and payloads and related input continuations for every received
origin. Its closure and state relations preserve allocation history and match
finite execution words. `SubstitutionOffers` also preserves exact current offers
and all three readiness outcomes. These are relations over the canonical process
and state types, not a second interpreter.

`Process.instantiate` discharges an input binder with a channel already represented
in the target environment. A newly received origin must first have a target slot.
The generated finite Petri client's Boolean/vector captures currently provide no
channel interpretation for this theorem. An adapter must establish that encoding
and actual-call correspondence in `Minerva.Verification`; pure capture transport
must not manufacture or duplicate native execution authority.

`Minerva.Process.Passage.Basic` composes a sender protocol with a receiver.
A terminal sender starts the receiver only when its acceptance function returns
a payload. Rejected terminal senders remain stopped upstream. Every downstream
state retains the actual sender and payload, including receiver failure states.
The exact reachability law identifies the sender execution, successful terminal
acceptance and receiver execution from that same payload. Bisimulation composes
when sender acceptance agrees and the selected initial receiver states are
related; observation equality also requires the chosen sender and receiver views
to agree. These are explicit premises, not consequences of token conservation.

`Passage.Examples` checks completion with a still-enabled underlying net,
distinguishable accepted/rejected terminal senders, and retained sender data on
receiver failure. The model uses the canonical transition system and does not
assert correspondence with Mary's Rust invocation or duplicate live authority.
Its protocol states are distinct from the older unconditional terminal-passage
model: rejection does not introduce a handoff step.

`Minerva.Process.Lexical.Basic` specifies static resolution in finite component
forests. Parent identifiers strictly decrease; local lookup selects the first
exactly equal name. Resolution follows a parent only after a local miss and
returns the exact scope and declaration index. Its derivation relation records
all intervening misses, and a successful origin lies on the ancestor chain.
Agreement along that chain suffices to preserve resolution, so unrelated scopes
can change independently. Uniform injective name renaming preserves coordinates;
sort rejection happens after resolution and cannot expose a shadowed outer name.

The finite-encoding laws weaken global injectivity to the exact comparisons
needed by an admitted query. An encoded declaration equals the supplied query
code exactly when its original name equals the original query. This condition
is required only along the queried scope's ancestor chain and preserves both
missing results and the complete returned coordinate. It supports bounded symbol
tables without assuming an injection of all strings into a machine word.
Injectivity among declarations alone is insufficient: an unknown query must not
collide with a known symbol. Spelling symbols also remain distinct from resource
coordinates; the same symbol can name separate declarations in different scopes.

`Lexical.Examples` checks nearest binding, ancestor fallback, sibling isolation,
wrong-sort shadowing, a noninjective-renaming counterexample, sufficient finite
encoding, unknown-query collisions, and distinct resources sharing a symbol.
This is a target
specification for the Rust expression compiler, not a generated-source theorem,
dynamic name extrusion, or a behavioral hiding result. The validator-to-forest
adapter and Rust lookup correspondence belong in `Minerva.Verification`. This
finite identifier forest does not duplicate the dynamically allocated origins
and bound-name environments in `Process.Scoped`.

The finite syntax bounds reduction length, but terminal runs may still be
blocked. Regression examples distinguish hidden partners, distinct restricted
channels at the same binder index, duplicate offers, and identical current
offers with different continuation outcomes. The offer set preserves readiness,
not multiplicity, successor states, or future progress. It is a reference
specification for an eventual interaction extractor, not that extractor or a
scalability result.

### Input choice sibling

`Scoped.InputChoice` is a sibling of `Scoped.Basic` with one more constructor:
`choice`, a binary sum of two input prefixes with two subjects, two
continuations and one environment. No output sum, mixed sum or priority. A sum
is one closure; a select consumes the output and the whole sum in one
reduction and exposes only the selected continuation. `rank_decreases`,
`frame` and the uniqueness laws hold. The exact prefix and origin accounting of
`Basic` becomes an inequality whose gap is the discarded alternative
(`Step.prefixes_discard`). `embed` is the identity on the six shared
constructors with a step correspondence in both directions, so `TokensOnly`,
stuckness, deadlock freedom and the lock encoding transfer to sum-free terms.
`Basic` is unchanged. The non-blocking acquire encoding is not
built here.

| Module under `Minerva.Process.Scoped` | Responsibility |
| --- | --- |
| `InputChoice` | Binary input sum, select rules, decrease, frame, accounting inequalities, sum-free embedding |
| `InputChoiceExamples` | Left and right select, discarded loser, one winner of a race, an embedded scoped step |

### Name passing and static channels

`StaticSeparation` defines when a state realizes a source up to erased strong bisimulation with
final states marked (`Realizes`), the counting law and the run bound at a source state, and the
static fragment (`StaticB`: no subject is a received name). Every realization forces both tests
(`realizes_tests`). The six-state source `S6` passes them, is realized by a five-closure term
whose input sends on the name it receives (`sep_realizes`), and is realized by no static term
(`static_not_realizes`). So name passing adds expressive power over static channels. The module
imports `Deadlock.SumFreeRunBound` for the two tests, as `InputChoice` imports
`Deadlock.Encoding`. No characterization of either class is claimed; the two tests are
necessary, not sufficient, for the static fragment.

| Module under `Minerva.Process.Scoped` | Responsibility |
| --- | --- |
| `StaticSeparation` | Realization, the counting law and run bound at a state, the static fragment, and `S6`: realized with name passing and by no static term |

## Vector systems

| Module under `Minerva.Process.Cubes` | Responsibility |
| --- | --- |
| `Defs` | Vector systems, runs, flips, legal cubes, the cube axioms, classes and their ending cubes, the properties `I1`, `I2`, `I2Local`, `I3`, `RightCancel`, `HasMeets`, `Cone`, and three one-step boxes |
| `Local` | Word and class lemmas; the local count gives the count, and a cone with right cancellation counts locally |
| `Exhibits` | Kernel-checked boxes: the top-filling axiom gives neither the forward axiom, nor `I1`, `I3` or the count |
| `Collinear` | Four collinear points: the forward axiom holds and the ending cubes of a class have no apex |
| `Forward` | Residuals after a first step; under the forward axiom left and right cancellation and the upward diamond |
| `Count` | Under the forward axiom the ending cubes of a class have alternating sum one, so the count holds; meets of prefix classes |
| `Least` | Under the forward axiom the least run of a class is the move-minimal one (`I3`) |
| `Split` | Over two parts with at most one common thread, classes and reachability factor as the products of the parts |
| `Start` | First-step cancellation, start squares, legal start cubes, and the count recursion at the source `J2` |
| `FirstStep` | With three threads under the top-filling axiom a first step cancels and two first steps start a square |
| `StartCount` | Cancellation and start squares at every shift give `J2` on three threads; `J2` from its class by class form |
| `Transpose` | `J2` at every shift iff `I2` at every shift, since `C * N = 1` iff `N * C = 1` for the cube and class matrices on a box |
| `Three` | With three threads the top-filling axiom gives `J2` and the count `I2` |
| `Chordal` | The pair graph of first steps, chordality at every legal vector, and the class by class form `J2Local` of `J2` |
| `ChordalStep` | With chordal pair graphs under the top-filling axiom a first step cancels and two first steps start a square, for any number of threads |
| `ChordalCount` | The cliques of a connected chordal graph have Euler characteristic one, so cancellation and start squares give `J2Local` and `J2` |
| `ChordalAll` | With chordal pair graphs the top-filling axiom gives `J2` and the count `I2` for any number of threads |
| `Fine` | Cancellation and `J2Local` at every shift give the class by class count `I2Local`, by inversion over classes; so with chordal pair graphs, and with three threads |
| `Joins` | Least common extensions of classes and of first steps, and pair graphs with no diamond |
| `JoinsGrid` | With left cancellation, least common extensions of first steps give those of classes, and greatest common prefixes; so under the forward axiom |
| `JoinsAtoms` | Under the top-filling axiom with block pair graphs, and with three threads, two classes with a common extension have a least one |
| `JoinsExhibit` | A kernel-checked diamond: top-filling and chordal, with no least common extension |
| `Euler` | The count recursion has one solution, which counts classes wherever the count holds; perfect elimination orders give chords |
| `Dirac` | Chordal graphs have simplicial vertices in every nonempty finite set (Dirac), so a pair graph is chordal iff it has a perfect elimination order |
| `Semaphores` | Semaphore programs with at most two waiters per semaphore satisfy the top-filling axiom, so with three threads the count holds |
| `Reduce` | A search that selects a source set after every selected run keeps every class of maximal runs and reaches every dead vector; stubborn sets are source sets; one selected thread everywhere gives one dead vector |
| `ReduceSem` | Closed thread sets of a semaphore program are stubborn, so a candidate selection guarded by the test keeps every class of maximal runs |
| `ReduceExhibit` | Two semaphore programs searched in full and with a closed selection reach the same dead vectors at the same depths |
| `PairSys` | A system whose legality is a conjunction of conditions on one and two threads satisfies both of Droste's cube axioms and the top-filling axiom |

## Deadlock designation

| Module under `Minerva.Process.Deadlock` | Responsibility |
| --- | --- |
| `Basic` | Final designation, stuck states, deadlock freedom, transport, progress, `sync` |
| `Scoped` | Finished readiness as the designation of the scoped calculus |
| `Examples` | Necessity of designation agreement, bisimulation, and `MustComplete`; restricted products |
| `Locks` | Lock systems, the wait-for dichotomy, permanence, termination, and the lock order law |
| `LockExamples` | AB/BA, AB/AB, re-acquire, leaked guard, unowned release, partial deadlock |
| `Cut` | The adapter cut at the first re-acquire: the same reachable states up to the dropped suffixes, the same stuck states and wait-for edges, a self-wait at each cut point |
| `CutExamples` | The golden skeleton rows: one cut in `reenter`, AB/BA stuck, AB/AB free, `reenter` not `WF` with a `WF` cut, the leak, the bystander |
| `Obstruction` | Leak-waits, the exact lock verdict without `Balanced`, and stuck shared or cyclic join targets |
| `ObstructionExamples` | Two-thread cycle, leaked guard with a waiter, balanced free program, unowned release, shared target, static join cycle |
| `Bound` | Schedule length at most the total script length, positions determine reachable states, and the count ∏ᵢ (Lᵢ + 1) |
| `BoundExamples` | Exact AB/BA count under the grid bound, a tight disjoint pair, tight and stopped schedules |
| `Reduction` | Independent set to stuck reachability of balanced nested lock scripts, both directions and the size |
| `ReductionExamples` | Deadlock-free triangle, stuck path and isolated pair, a marker-serialized single vertex, the repaired defect instance |
| `Control` | Supplied control presentations, exact script correspondence, static predicates and independent local runs |
| `Ratchet` | Three-lock followers and pacers, the exact count threshold and infinitely many contextual classes |
| `RatchetExamples` | A 47-state deadlock-free pair and two explicit stuck schedules |
| `Supersequence` | Count-constrained common supersequences as stuck reachability over 2k + 2\|A\| + 1 locks |
| `SupersequenceExamples` | An explicit stuck schedule, repeated-letter refusal and crossed-string controls |
| `TryLocks` | Tree lock scripts with a non-blocking try, path predicates, termination, no wait at a try, the list embedding |
| `TryLocksExamples` | One winner among three tries, failed tries on held locks, a try that creates a deadlock, the parallel macro's second step |
| `TryEncoding` | Tree lock scripts with a try as input-choice processes, two channels per lock, one-step strong bisimulation, race audit, deadlock transport |
| `TryEncodingExamples` | One winner of three encoded tries, a self-held try that fails on both sides, the transported try deadlock, the parallel macro against the sum |
| `SumFreeNoGo` | The non-output count per step, equal run lengths to residue-free designations, the erased lift, W2, forced residue, no sum-free W2 under `TokensOnly` |
| `SumFreeNoGoExamples` | The try encoding of W2 reaches `TokensOnly` by runs of lengths 3 and 4, so the count fails for the sum |
| `SumFreeRunBound` | The non-output budget, the run bound, and the bound through an erased realization |
| `SumFreeRunBoundExamples` | A source with one final run and a longer run is not realized under `TokensOnly` |
| `Projection` | Projection of lock programs to thread sets, the bridge to the renumbered subtype form, the cutoffs at min(threads, locks) and at used locks, renaming, and the copy theorem with the per-word cap |
| `ProjectionExamples` | `Balanced` needed (two `+a`), `WF` needed (one unowned release), sharp copy caps for `W 2` and `W 3`, four copies to two, a re-acquire kept once |
| `Sharing` | The sharing graph of a lock program: a tracked thread waits for at most one thread, and for another thread only if the two share a lock; for `WF`, `Balanced` programs over a finite thread type whose sharing graph is a forest, a stuck state is reachable iff the restriction to one thread or to two sharing threads reaches one, and without a re-acquire iff the restriction to two sharing threads does |
| `SharingRing` | Rings of the sharing graph: for `WF`, `Balanced` programs over a finite thread type a stuck state is reachable iff the restriction to the threads of some nonempty ring reaches one, so a bound `c` on the length of rings bounds the restrictions to check by `c` threads |
| `Incidence` | The thread-lock incidence graph: for `WF`, `Balanced` programs over a finite thread type a stuck state is reachable iff the restriction to one thread, or to the threads of some cycle of the incidence graph with distinct threads and distinct locks, reaches one; without a re-acquire of a held lock, a program with no incidence cycle is deadlock free |
| `Splice` | Source words inside target words under an injective lock map: the window pull-back, the embedding push-forward and solo runs that end or stop at a re-acquire |
| `Guarded` | Guarded concatenation: copies of one word reach a stuck state iff a projection to at most that many roles does; staging, static predicates, nesting and the cutoffs |
| `GuardedExamples` | Bare concatenation creates a deadlock, the exact population on three roles, the staging schedule, a re-acquire role, `Balanced` needed for `WF` roles, a failure of the converse without `WF` and `Balanced`, `WF` needed by the window pull-back |
| `GuardedRing` | The ring of n + 2 threads: stuck as a whole, ordered without any one thread, and its guarded word stuck with exactly n + 2 or more copies |
| `OneWord` | Count-constrained common supersequences as copies of one word over 3k + 3\|A\| + 1 locks, and independent sets of size k as k copies of one word over n + m + 2k locks, with the word lengths |
| `OneWordExamples` | A stuck instance with three copies of a 44-operation word, a deadlock-free instance with five, the path word stuck with two copies and the triangle word free with three |
| `SupersequenceLength` | Length-bounded binary common supersequences as prescribed counts over three letters, hence as k + 3 scripts over 2k + 7 locks and as copies of one word over 3k + 10 locks, with the cap at the total input length |
| `SupersequenceLengthExamples` | A bit-pair code that fails without a delimiter, the split premise, crossed strings stuck at budget three and free at budget two |
| `SupersequenceAlphabet` | Length-bounded common supersequences over d letters as prescribed counts over d + 1 letters by the cyclic code, hence as k + d + 1 scripts over 2k + 2d + 3 locks and as copies of one word over 3k + 3d + 4 locks; prescribed counts as one length bound with a guard for each letter, the quota cap and upper quotas |
| `SupersequenceAlphabetExamples` | The codes of `01` over three letters and of `3` over four, the code of `011` against `tern`, the unshifted code failing, crossed strings with feasible and infeasible counts, a guard that is needed, a capped quota, and `01`, `12` stuck at budget three and free at budget two as scripts and as one word |
| `Grid` | Lock programs on position vectors: the exact step rule on prefix held sets, executions as grid paths, legality, the edge lemma and the two-thread sink lemma |
| `GridExamples` | The 17-state pair with a reached sink, a legal vector that is not reached and 18 legal vectors; a re-acquire against the edge lemma; four illegal vectors of one repeated lock |
| `LockSys` | Every lock program as a vector system with no side condition on its words: the grid step, grid reachability and stuck states read in it; reductions decide deadlock; determined by pairs, so the count, least common extensions and the least-run test hold |
| `SupersequenceClique` | Partitioned clique on r classes as a binary common supersequence with prescribed counts over r + 1 strings, hence as r + 3 scripts over 2r + 7 locks and as copies of one word over 3r + 10 locks; gaps of binary words, the witness of a clique and the converse by slot boundaries |
| `SupersequenceCliqueExamples` | Gaps of a five-letter word, the equal count of ones needed by the gap lemma, the constants for two classes of two vertices, and the two graphs on two singleton classes: stuck with the edge, deadlock free without it |
| `IllFormed` | A program that is not `WF` always reaches a stuck state, deadlock-free programs are `WF`, and guarded concatenation, its lock-count cutoff and the projection cutoff for `Balanced` programs with no `WF` premise |
| `IllFormedExamples` | The lone release stuck, the lone pair deadlock free, two guarded copies of the lone release stuck, and the cutoff by used locks failing without `WF` |
| `Classes` | Growth of contextual classes of lock words: followers of distinct strings are separated by `WF`, `Balanced` contexts without re-acquires, so nine locks carry 2 ^ N classes among words of 4N + 6 operations; a five-lock family restates the three-lock result of `Ratchet` |
| `ClassesExamples` | The followers of the empty string and of one letter are not equivalent; the followers of `0 1` and `1 0` are separated; the follower of the empty string |
| `Clone` | Interval-pair clones: two threads with no re-acquire reach a stuck state iff their expansion to words that acquire each lock at most once does; for `WF` threads this holds for every order of the clones inside the blocks, and the canonical expansion needs no `WF` premise |
| `CloneExamples` | An explicit expansion, a deadlock-free pair with repeated intervals, a stuck pair, a leaky pair, a re-acquire against the equivalence, and a pair that is not `WF` |
| `CloneOrdered` | Ordered interval clones: over any finite, linearly ordered type of threads, programs with no re-acquire reach a stuck state iff their expansion to acquire-once words does; for `WF` programs this holds for every layout whose acquire blocks follow one common rank of the clones, and the canonical expansion needs no `WF` premise |
| `CloneOrderedExamples` | Three copies of `+a -a`: deadlock free; the cyclic pairwise blocks stuck; cyclic blocks with private clones stuck although they list the bundles; the canonical expansion as explicit words, deadlock free |
| `Hull` | The north-east hull of the boxes of two acquire-once words: for `WF` words a stuck state is reachable iff some grid vector outside the hull has an unfinished thread and every step of an unfinished thread from it enters the hull; single source, first entry, avoidance |
| `HullExamples` | The pair `+B +A -B -A`, `+A +B -A -B`: the witness (1, 1) with both successors illegal and the stuck state through the test; the legal hull vector (3, 3) |
| `Walk` | The priority walk and its basin: for a priority list that contains every thread, a stuck state is reachable iff the origin is outside the basin or some move leaves the basin from a vector reached inside it; the walk of the remaining length decides the basin, and the final vector is its only sink |
| `WalkExamples` | The 17-state pair with the origin in the basin, the exit at the origin and 23 of 25 vectors in the basin; `+A` beside `+A` with the origin outside the basin; an exit two moves inside the basin; a deadlock-free pair with an unreached exit |
| `Fill` | The completed grid: at every vector with no enabled thread, one added move of the first unfinished thread of a priority list; each move advances one unfinished thread by one and lowers the remaining length by one, the final vector is the only sink inside the words when every thread is in the list, and for every list a stuck state is reachable iff the completed grid reaches a vector with an unfinished thread and no enabled thread |
| `Exclusion` | Exclusion mazes as lock programs: a word of partners per thread and excluded pairs of counter values; one lock per excluded pair, acquired in increasing partner value; the words are `WF`, `Balanced` and acquire no lock twice, and over a finite thread type a stuck state is reachable iff the maze reaches a dead end; a dead end of the restriction to a set of threads lifts to the maze, whose reachable vectors project onto those of the restriction; the word length bound, the block layer and capped commitment |
| `ExclusionExamples` | Two threads of three steps: the crossed pairs (1, 2) and (2, 1) reach the dead end (1, 1) and realize `+A +B -A -B` beside `+B +A -B -A`, stuck; the single pair (1, 1) reaches no dead end |
| `ExclusionKnot` | Three threads of four rounds and eleven excluded value pairs: no dead end is reachable, the vector (5, 5, 5) is blocked, every pair of threads reaches its projection in its own restriction, and the vector is unreachable |
| `ExclusionPlane` | Three threads of which threads 0 and 2 exclude nothing: a vector of the box is reached iff the restrictions to `{0, 1}` and `{1, 2}` reach its projections, and the maze reaches a dead end iff one of the two restrictions does |
| `ExclusionBoundary` | Block-boundary transfer: over a finite thread type a vector inside the words is reached by the maze iff the lock program reaches its boundary, the letter counts of the first blocks; with no reachable dead end the lock program also reaches no stuck state |
| `RunClasses` | Runs up to exchange in a system with pairwise conflicts: two runs with the same steps are joined by flips of adjacent steps iff they pass every closed pair on the same side |
| `RunClassesMaze` | The pairwise system of an exclusion maze on positions: a vector is reached iff it is the vector of a run inside the words, and the side form for maze runs |
| `RunCountEnd` | Runs of one class that end with given threads: a last step bubbled to the end, a run of the class ending with any list of last steps, and the legal cube they span |
| `RunCountMap` | A run at the foot of a legal cube followed by threads of the cube: a run, the sides of the short run kept, and every appended thread a last step of the class |
| `RunCount` | The number of flip classes of runs to `t`: one at a legal origin, none at an illegal vector, and for `t ≠ 0` the alternating sum of the counts one step back over the nonempty thread sets with a legal cube below `t` |
| `EntrySelection.Main` | Entry selection: for `n ≥ 2` and a strictly sorted list of upward edges, the three-thread maze `table n es` reaches a dead end, and its lock program a stuck state, iff node `n - 1` is reachable from node `0`; without the shift of its last band the table reaches no dead end and reaches a goal vector, and its lock program the boundary of that vector, iff the node is reachable (`Unshifted`); the lock words have polynomial length and lock count (`Size`), and the equivalence fails at band spacing ten (`Spacing`); for an arbitrary digraph the lock program of the table of its time expansion reaches a stuck state iff `t` is reachable from `s` (`Layering`), and so does that of its padded expansion, whose k-th pair is arithmetic in k (`LayeringPad`); 29 further modules under `Deadlock/EntrySelection/`, mapped in its README |
| `Clock.Main` | A clock and one thread per counter: for a nondecreasing counter machine with `k` counters bounded by `n` and checks `cs`, the maze `table n cs` over `k + 1` threads reaches `goal n cs`, and its lock program the block boundaries of that vector, iff the machine accepts; the step words have polynomial length; the other modules under `Deadlock/Clock/` are mapped in its README |
| `Clock.Few` | Few locks: a cover of the clock table by 35 products per pair of threads, whose lock program over `35 (k + 1)²` locks reaches the block boundaries of the goal iff the machine accepts; product mazes and their lock words, which reach the block boundaries of exactly the vectors the maze reaches (`Realize`) |
| `Clock.CoverStuck` | Stuck states of product mazes: under an ordering discipline on the acquires, the lock program of a product maze reaches a stuck state iff the maze reaches a dead end (`RealizeStuck`); a product cover with the same words that excludes every wall of a maze and no pair on its reachable vectors has the same reachable vectors and dead ends, so its lock program decides deadlock of the maze |
| `RoundRobin` | Round-robin mazes: words that repeat one round through every partner in increasing index; counters inside a round and at its end, the partner of a step, the shape of a position, a whole round whose new value no partner excludes, and reachability between two vectors of round ends |
| `Token.Main` | A clock, a token and one thread per counter: for a nondecreasing counter machine with `k + 1` counters, the maze `Token.table n cs` over `k + 3` threads has `target n cs` as its only reachable dead end, reached iff the machine accepts, so its lock program reaches a stuck state iff the machine accepts; the step words have polynomial length; 15 further modules under `Deadlock/Token/`, mapped in its README |
| `Depth2` | Depth-two lock scripts: stuck reachability is exactly a rainbow cycle of the coloured lock graph, universality, a colour-subset checker |
| `Depth2Blocks` | General depth-two blocks (one outer lock, several inner pairs): stuck reachability is exactly a rainbow cycle of the held-before graph, a stack-scan recognizer, the checker bridge |
| `Depth2BlocksExamples` | The smallest adjacent-graph miss, a block with three inner pairs, the rainbow triangle as a general-block program |
| `Depth2Examples` | Stuck rainbow triangle, deadlock-free triangle with a repeated colour, the depth-three boundary |
| `HistoryWords` | Lock words: the stack of outstanding acquires, final acquisitions, persistence below a held lock, acquisition histories |
| `History` | Theorem AH: exact joint reachability of `Nested`, `NoReacquire` endpoint tuples by disjoint held sets and an acyclic history union |
| `HistoryExamples` | The triple that passes every pair, the X and X' pin, the 17-state pair off `Nested`, the re-acquire off `NoReacquire` |
| `Pattern` | Theorem PATTERN: `Nested`, `NoReacquire`, `Balanced` deadlocks are potential cycles; DESCENT from an unreachable tuple to a reachable wait cycle |
| `PatternCheck` | A decidable search for potential cycles over `Fin n` threads, and the decided stuck verdict |
| `PatternExamples` | A certificate whose tuple is unreachable yet stuck, checker verdicts, the 38-state pair off `Nested`, the leaked guard off `Balanced` |
| `TwoNames` | Theorems E2 and P2: two-name endpoint tuples by singleton strength; a `WF`, `NoReacquire`, `Balanced`, `TwoNames` program is stuck exactly when it has a potential cycle; the `Descends` interface off every class, with `Nested` and two-name instances |
| `TwoNamesExamples` | The 17-state pair in the class, both descent branches, the FIFO, minimum and acquire-once pairs off `TwoNames`, premise witnesses for E2, `descends_twoNames` and the forward half of P2, a non-nested deadlock-free pair |
| `Join` | Finite mutex and one-use join scripts, mixed wait cycles, completion consumption and termination |
| `JoinExamples` | Guard-held join, release-before-join, spent completion, self-join and partial mixed deadlock |
| `JoinEncoding` | Finite mutex/join scripts as scoped processes, completion inventories and exact bisimulation |
| `JoinEncodingLaws` | Executions in both directions and mixed-cycle diagnosis for encoded processes |
| `JoinEncodingSource` | Mixed `encode` as a source with unique identities and conserved run inventories |
| `JoinEncodingExamples` | Atomic completion exposure, universal repair, duplicate consumers and admission boundaries |
| `JoinProtocol` | Closed scoped source witnesses for a mutex-held join and its repair schedule |
| `Relabel` | Stuckness and deadlock freedom do not depend on labels |
| `Encoding` | Lock programs as scoped processes, the `TokensOnly` designation, the bisimulation |
| `EncodingLaws` | Wait cycles, the lock order law, and channel renaming for encoded processes |
| `EncodingSource` | `encode` as a `Source` with unique prefixes, and its run invariants |
| `EncodingExamples` | Encoded AB/BA and AB/AB, finished readiness, leaked guard, no lock, no `WF`, output-prefix release |

A final designation is a predicate on states, separate from the step relation.
A stuck state is terminal and not final. Deadlock freedom from a root is the
interior of "terminal implies final". The progress form is equivalent: every
reachable state is final or has a step. `accepted` makes a Passage acceptance
function into a designation; a stuck sender is then exactly a rejected
terminal sender.

A bisimulation transports stuckness and deadlock freedom when related terminal
states agree on the designation. The examples show that this agreement is
necessary, and that a simulation in either direction does not transport
deadlock freedom. Under `MustComplete`, deadlock freedom holds exactly when
every reachable state can reach a final terminal state. A divergent loop shows
that the premise is necessary: it is deadlock free and has no completion.

The unrestricted `sync` product keeps deadlock freedom under the conjunctive
designation, because interleaving cannot block. A product restricted to
synchronized labels can be stuck at its root although each component is
deadlock free. In the other direction, `closed_components_open_product` in
`MinervaOrder.Spine` concerns terminality on silent labels only: two
components with no silent step synchronize into a silent step. Those components
have communication steps, so they are not stuck.

In the scoped calculus the designation is finished readiness. A stuck state is
exactly a blocked state, and deadlock freedom is the absence of a reachable
blocked state. Both transport along origin renaming and along the structural
substitution relation. The reduction system is closed. For an open component,
blockage is not a whole-program deadlock claim.

`Locks` models threads that run fixed programs of `acquire` and `release`
operations. A lock has at most one holder. `acquire l` needs `l` free, so a
re-acquire by the holder blocks. `release l` needs the thread to hold `l`. A
state is final when every program is empty. `WF` (a thread releases only a lock
it holds at that point) and `Balanced` (a thread ends with no lock held) are
separate static predicates on programs. From a root with every lock free, the
holder map is the held sets of the executed prefixes.

In a reachable terminal state of a `WF` system, every unfinished thread waits
at an acquire of a held lock. With finitely many threads, holders from an
unfinished thread lead to a wait-for cycle or to a finished holder, a leaked
guard. `Balanced` excludes the leak. A wait-for cycle persists along every
step, so no state reachable from it is final, although other threads can still
step. With finitely many threads every lock system terminates, so a reachable
wait-for cycle gives a reachable stuck state. For `WF` and
`Balanced` programs, deadlock freedom is exactly the absence of a reachable
wait-for cycle. The lock order law follows: when each acquire is above every
lock held at that point in a strict order, `WF` and `Balanced` programs are
deadlock free. The exhibits show that neither `WF` nor `Balanced` can be
removed from the law.

These are model-level theorems. They make no claim about a Rust source program.
Like `Passage.Basic`, `Deadlock.Basic` is stated over the generic step relation
and imports only the permitted transition foundations.

`Join` adds thread joins to finite mutex scripts without changing `Locks`.
All threads are already present at the root. A join waits for its target's
remaining script to be empty and consumes its completion once. `joined` records
that consumption separately from the mutex holder map. `JoinLinear` admits at
most one join occurrence per target across the whole script family. It is
separate from `WF` and `Balanced`: release validity, guard discharge and completion
linearity have different failure modes. Executed prefixes account for both
mutex holders and spent completions through `Tracks`.
`JoinedFinished` separately requires every consumed completion to belong to a
finished thread. It holds at the root and is preserved by every step; prefix
accounting alone does not imply it.

Mixed wait edges point from a mutex acquire to its holder or from a join to its
unfinished target. A wait cycle persists while other threads run and excludes
every later final state. A reachable terminal unfinished state of `WF` and
`JoinLinear` scripts has a mixed cycle or a finished mutex holder. `Balanced`
excludes that leak. With finitely many threads every step consumes one operation,
so a partial mixed cycle leads to a stuck state. Under all three admission
predicates, deadlock freedom is exactly the absence of a reachable mixed cycle.
Mutex ordering alone does not suffice: a parent can hold the only mutex while
joining a child that waits for it.

`JoinOrder` places mutexes and thread completions in one resource sum with a
strict order. Each acquire or join must request a resource above the caller's
completion and every mutex held at that prefix. Releases request no resource.
Prefix tracking makes requested resources increase along every mixed wait
path, excluding a cycle. Together with `WF`, `Balanced` and `JoinLinear`, this
is a sufficient deadlock-freedom certificate. The order condition alone does
not exclude leaks or repeated completion consumers. `JoinOrderEncoding`
transfers the certificate to scoped processes, and `JoinOrderExamples` accepts
release before join while rejecting held-across-join at every natural ranking.
This rule preserves the existing mutex-only order law; refusal is not evidence
of deadlock.

`Obstruction` closes the leak half of the lock dichotomy. A leak-wait is a
thread at an acquire of a lock whose holder has finished. It persists along
every step, so it leads to a stuck state. For `WF` programs, deadlock freedom
is exactly the absence of a reachable wait-for cycle and of a reachable
leak-wait. The theorem has no `Balanced` premise: balance only excludes the
leak-wait. `WF` stays, because an unowned release is stuck with neither
obstruction. For joins, a completion named by two join operations (a family
that `JoinLinear` rejects) or a cycle in the static join graph makes every
maximal execution stuck. These two join theorems need no `WF`, `Balanced` or
`JoinLinear` premise. Their converse for lock-free scripts is not mechanized.

`Bound` counts executions and states of lock programs. Each step consumes one
operation, so every path has length at most the start `rank`, and from the root at
most the total script length. Two states reachable from one root with the same
remaining lengths are equal, with no `WF` premise: the holders are the held sets
of the executed prefixes. So the reachable states number at most ∏ᵢ (Lᵢ + 1), and
at most (L + 1) ^ n for n threads with longest script L. This is a counting bound,
not an algorithm or a work constant. A decidable closed schedule family gives the
exact count. Joins are not treated.

`Reduction` reduces INDEPENDENT SET to stuck reachability. A graph with n vertices
and m edges and a slot count k ≥ 2 give k threads over n + m + k locks: a marker for
each vertex, a lock for each edge, a ring lock for each slot. Each thread runs one
block per vertex: the guards of the vertex, its own ring lock, the next ring lock,
then all releases in reverse order. The scripts are `WF`, `Balanced`, nested and free
of re-acquires. An independent set of size k gives a reachable stuck state with a
wait-for cycle through all k threads. Every reachable stuck state gives an
independent set of size k: the markers make the chosen vertices distinct. For a
loopless edge list the total length is k (6n + 4m). The equivalence is the
correctness of the reduction; the NP-hardness transfer stays a paper statement.

`Control.Presentation` supplies each thread's next operation, remaining script and
held locks, with laws connecting them. Its representation relation preserves and
reflects steps, finite reachability, terminality and finality of `Locks.system`.
It derives `WF`, `Balanced` and, with a separate acquisition premise,
`NoReacquire`, and supports runs that move independent threads one at a time.
The presentation is supplied, rather than inferred from arbitrary scripts.

`Ratchet` fixes three locks and two threads. Its follower with k units beside
its pacer with j handovers reaches a stuck state exactly when k < j; deadlock
freedom is exactly j ≤ k. Every pair is `WF`, `Balanced` and `NoReacquire`, where
`NoReacquire` forbids taking a lock while still holding it and permits taking a
released lock again. Distinct followers are separated by one admissible pacer,
so no finite summary decides all those contextual verdicts. Three locks suffice
for infinitely many contextual classes (Q393). The two-lock four-class report is
bounded empirical evidence only. This result alone does not decide FPT in the
lock count.

`Supersequence` gives a count-constrained common-supersequence reduction. For k
strings over a finite alphabet A with decidable equality and k + |A| ≥ 2, it uses
k follower threads and one pacer per letter, with exactly 2k + 2|A| + 1 locks. Under a
fixed-point-free ring successor that reaches every thread from every thread,
stuck reachability is equivalent to a common supersequence with exactly L(a)
occurrences of each letter a. `exists_ring_scripts` supplies such a ring when
k + |A| ≥ 2, together with `WF`, `Balanced` and `NoReacquire`. Follower length is
4|xᵢ| + 6 and pacer length is 2k + 4L(a) + 6. These are model theorems and size
equalities; no runtime bound or complexity class is formalized. The controls
include an explicit script schedule and positive and negative binary-alphabet
instances. The five leaves remain outside the public Process root and are built
by the existing `Minerva.Process.*` glob, with 166 exact standard-axiom guards.

The external complexity corollary uses Pietrzak's binary SCS hardness result
([Theorem 1 and Section 3.1](https://crypto.ethz.ch/publications/files/Pietrz03.pdf),
JCSS 67(4), 2003, doi:10.1016/S0022-0000(03)00078-3). For a length budget λ below
the sum S of input lengths, enumerate the λ + 1 binary count vectors; at λ ≥ S,
concatenation answers yes directly. This cap makes the query count and explicit
script sizes polynomial even for a binary-encoded budget. Each query has
m = 2k + 5 locks and n = k + 2 threads, so q distinct scripts satisfy
m + q ≤ 3k + 7. This gives hardness for W[1] under parameterized polynomial-time
Turing reductions in m and in m + q (Q366 and Q392), outside Lean. A many-one
hardness proof from length-SCS, XNLP-hardness and hardness with constant q remain
outside this slice. No novelty claim is made.

`TryLocks` adds `tryLock l yes no` to lock scripts, so a script is a finite tree.
On a free lock the try takes the lock and continues in `yes`. On a held lock, also
one that the caller holds, it continues in `no` at once and changes no holder. A
try is always enabled and is never the source of a wait-for edge. `WF`, `Balanced`
and `Tracks` are the list predicates along the path from the root; a failed try
adds nothing to the held set. The sum of script depths decreases on every step, so
every execution is finite. For `WF` and `Balanced` tree programs, deadlock freedom
is the absence of a reachable wait-for cycle, as for lists. Deadlock freedom does
not survive an added try: a successful try holds a lock (`tryLock_creates_deadlock`).
List scripts embed as linear trees with the same steps, labels, predicates and
deadlock verdict. The pins witness the first N4 defect (the extra step after a
success) on one instance; the second defect (the leftover free-channel input after a
self-held failure, which makes a source-final state fail `TokensOnly`) is not pinned.
In the scoped calculus, a try as two parallel guards has a second step after the
success step, so no bisimulation relates it to the one-step try. Owed (Q322): the leak-inclusive verdict, the state
bound and the order law along paths.

`TryEncoding` translates tree lock scripts into `Scoped.InputChoice`.
Each lock has a free and a held channel and exactly one token, on the channel of
its holder entry. An acquire is an input on the free channel, a release an input
on the held channel; each continuation exposes the other token. A try is a sum:
the left guard takes the free token and exposes a held token, the right guard
takes the held token and exposes it again. Each lock operation is one reduction.
Forward, every source step is one sibling step by the same thread; backward, under
`WF`, every sibling step is one source step of its mover. With labels projected to
threads or erased, the relation is a strong bisimulation. Winners of a race agree
on both sides, and a try on a held lock fails on both sides, also for the holder.
`Final` is `TokensOnly` at every related pair, so a `WF` tree lock system is
deadlock free exactly when its encoding is. No weak or coupled transport, n-ary
try, sum-free encoding, priority or reentrant acquire is claimed.

`SumFreeNoGo` shows that the sum is necessary. A `Scoped` step consumes
exactly the prefixes of its action, and each action consumes exactly one prefix that
is not an output. So every run from one state to a state with no input and no silent
prefix has one length. `TokensOnly` is such a designation. The law lifts through a
strong bisimulation with labels erased whose terminal pairs agree on finality. W2
(a try and release on lock 0 beside an acquire and release of it) is `WF` and
`Balanced` and has final runs of lengths 3 and 4. So no sum-free state is erased
strongly bisimilar to W2 under `TokensOnly`; with any designation, some related final
terminal pair keeps an input or silent prefix. A `choice` step discards one
alternative, so the encoding of W2 in the sibling has runs of both lengths. Nothing is
claimed for designations that accept residue; the bound over a uniform class stays a
conjecture (Q339).

`SumFreeRunBound` adds a second test. The non-output prefixes of a state, its budget, bound
every run from it (`run_bound`); through the same erased lift, a target state related to a source
state with a final maximal run of length `d` has budget `d` (`related_budget`), so no run of the
source from there is longer than `d` (`realized_run_bound`). The source RB (r → f with f final,
r → x → y) passes the counting law and fails the bound, so no sum-free state realizes it under
`TokensOnly` (`rb_not_realized` in `SumFreeRunBoundExamples`).

`Projection` deletes threads. `restrict P S` gives the threads outside `S` the
empty word. A deleted thread takes its acquires with its releases, so a reachable
state of `P` projects to a reachable state of `restrict P S` with the same remaining
words on `S`, and a projected schedule lifts with the other threads at the root.
For `WF` and `Balanced` programs, a stuck state has a wait-for cycle; the forward
closure of a thread on it is closed, and each of its threads holds a lock. So `P`
reaches a stuck state iff some projection to at most min(threads, locks) threads
does; the bound also holds with the number of locks that the words acquire. The
padded form `restrict P S` and the program of the threads of `S` alone agree on
stuck reachability. Renaming threads keeps reachability. If every thread outside
`S` has at least as many copies of its word in `S` as the word acquires locks, `P` and
`restrict P S` agree on stuck reachability. `WF` and `Balanced` are needed, and
the cap is sharp for the words `W 2` and `W 3`. No complexity statement is made,
and the explorer does not project.

`Sharing` reads that cutoff on the sharing graph (Q488). `Shares P i j` holds for distinct
threads whose words mention a common lock, and `sharing P` is the simple graph of that relation.
In a tracked state a thread waits for at most one thread (`waitsFor_functional`), and for
another thread only if the two share a lock (`shares_of_waitsFor`). In a forest, a functional
relation whose steps between distinct points are edges has cycles of length one or two only
(`exists_two_cycle`). So for `WF` and `Balanced` programs over a finite thread type whose
sharing graph is acyclic, a stuck state is reachable iff `restrict P {i, j}` reaches one for
some `i = j` or some sharing pair (`stuck_iff_pair_of_forest`), and with
`Reduction.NoReacquire` also iff some sharing pair does (`stuck_iff_edge_of_forest`). The edge
form needs `NoReacquire`: a lone thread `+a +a -a` is stuck and has no edge. `SharingRing`
drops the forest. A `Ring P l` is a list of distinct threads in which each shares a lock with
the next and, with more than one thread, the last with the first; a stuck state is reachable
iff the restriction to the threads of some nonempty ring reaches one (`stuck_iff_ring_restrict`),
and if no ring has more than `c` threads, iff the restriction to some set of at most `c` threads
does (`stuck_iff_small_restrict`). No complexity bound and no maze form over `Exclusion.Maze` is
stated. The two leaves add 12 exact axiom guards.

`Incidence` reads the same cutoff on the bipartite graph of threads and locks, in which a thread
is joined to every lock its word mentions. An `IncCycle P` passes through at least two distinct
threads and as many distinct locks, lock `k` mentioned by threads `k` and `k + 1`; its thread
list is a ring (`IncCycle.ring`). In a wait-for cycle of a reachable state, each of `c ≥ 2`
threads waits at a lock that the next one holds, and these locks are distinct. So for `WF` and
`Balanced` programs over a finite thread type, a stuck state is reachable iff the restriction to
one thread, or to the threads of some incidence cycle, reaches one
(`stuck_iff_incidence_restrict`), and a bound `c ≥ 1` on the threads of incidence cycles decides
deadlock on sets of at most `c` threads (`stuck_iff_small_incidence`). With
`Reduction.NoReacquire` as well, a program with no incidence cycle is deadlock free, with no
exploration (`deadlockFree_of_incidence_acyclic`). Roscoe's Rule 14 for CSP networks and the
locking-policy theorems of Yannakakis, Papadimitriou and Kung give sufficient conditions or work
in a restricted model; this is the exact equivalence for `WF`, `Balanced` words with
re-acquisition allowed. No complexity bound is stated. The leaf adds 7 exact axiom guards.

`Splice` relates a source program to a target whose words contain mapped source
words, for an injective map of the locks. `reach_window` pulls back: when distinct
target threads have executed prefixes that end with mapped prefixes of distinct
source words, the source reaches those prefixes with the other threads at the root.
It needs `WF` of the source and nothing of the target outside the windows.
`reach_embed` pushes forward: from a state where distinct threads stand at mapped
source words and every mapped lock is free, each source run is a target run.
`reach_solo` runs one thread alone through free locks; the run ends with the held
set of the word or stops at an acquire of a lock that the thread holds.

`Guarded` writes the word of each role between an acquire and a release of a fresh
guard and concatenates the blocks in a given order. Every thread runs that one word.
For `WF` and `Balanced` programs and an order that lists each role once, the copies
over a finite thread type reach a stuck state iff some projection of the program to
at most that many roles does (`stuck_copies_iff`). With at least as many threads as
roles, or as min(roles, locks), this is stuck reachability of the program itself.
A thread on a wait-for cycle is inside a block and holds its guard, so two threads
of one cycle are in different blocks; roles enter their blocks from the last to the
first. `NoReacquire` is not a premise. `Balanced` is needed: `WF` roles that keep a
lock can be deadlock free while their copies are stuck
(`GuardedExamples.unbalanced_needed`). Without `WF` and `Balanced` the converse
fails as well (`leak_carries`); that pin does not separate the two premises. The lock type gains one guard for each role,
so the construction trades distinct words for locks. `OneWord` composes it with
`Supersequence`: k strings over A with prescribed letter counts have a common
supersequence iff at least k + |A| copies of one word over 3k + 3|A| + 1 locks reach
a stuck state; the word has 4|xᵢ| + 8 operations for each string and 2k + 4L(a) + 8
for each letter. It also composes with `Reduction`: for 2 ≤ k, a graph with n
vertices and m edges has an independent set of size k iff at least k copies of one
word over n + m + 2k locks reach a stuck state; without loops the word has
k (6n + 4m + 2) operations, and it is `Nested` (`Guarded.nested_copies`), so the
nested class contains this one-word family. These are model equivalences and size equalities (,
Theorem G). The W[1]-hardness and NP-hardness readings for one literal word are paper
consequences outside Lean.
`GuardedRing` shows that the population bound is attained at every size. The ring of
n + 2 threads, each taking its own lock and then the next, reaches a stuck state, and
every proper projection of it is ordered, hence deadlock free. So the copies of its
guarded word, 6 (n + 2) operations over 2 (n + 2) locks, reach a stuck state iff
there are at least n + 2 of them: no fixed number of copies decides one word.

`SupersequenceLength` removes the prescribed counts from the source problem. Write a
binary word, a delimiter, then its complement: one delimiter and as many of each bit
as the word is long. Binary strings have a common supersequence of length at most
`len` iff their codes have a common supersequence with one delimiter and exactly
`len` of each bit (`scs_iff_tern`): a witness splits at its delimiter, each string
embeds in the first half and in the complement of the second, and the shorter half
is a witness. So length-bounded binary supersequence is stuck reachability of k + 3
scripts over 2k + 7 locks, and of at least k + 3 copies of one word over 3k + 10
locks with 8S + 18k + 8 len + 28 operations, S the total input length; a budget above
S is S. This is one instance, not one query for each count vector. Pietrzak's
W[1]-hardness of the source problem stays a paper statement, and so does every
complexity reading.
The eight leaves stay outside the public Process root, with 109 exact axiom guards.

`SupersequenceAlphabet` does the same over d letters. Write the word and its shifts by
1, ..., d - 1 on `Fin d`, between d - 1 delimiters: as many of each letter as the word
is long. Strings over d letters have a common supersequence of length at most `len`
iff their codes have one with d - 1 delimiters and exactly `len` of each letter
(`scs_iff_cyc`): a witness cuts at its delimiters, each string shifted by j embeds in
piece j, and the shortest piece shifted back is a witness. So the length problem over
d letters is stuck reachability of k + d + 1 scripts over 2k + 2d + 3 locks, and of at
least k + d + 1 copies of one word over 3k + 3d + 4 locks. Conversely, prescribed
counts q are one length bound: add the guard `a ^ min (q a) (M a)` for each letter,
M a its occurrences in the strings, and bound the length by the sum of the guards
. Every complexity reading stays a paper
statement. The two leaves add 40 exact axiom guards.

`Grid` reads the lock semantics on position vectors. The held set of a thread at a
position is the held set of its prefix; a vector is legal when the positions are
inside the words and the held sets are pairwise disjoint. `Enabled` is the rule of
`Locks.fire` on positions: an acquire needs its lock outside every held set, the own
one included. Executions from the root and grid paths from the origin correspond
with no premise on the words, so a stuck state is reachable iff the grid reaches a
vector with an unfinished thread and no enabled thread (`stuck_iff`). For `WF` words
with no re-acquire, an unfinished thread at a legal vector is enabled iff its
successor vector is legal (`enabled_iff_legal`); at a re-acquire the successor is
legal and the thread is blocked, so the exact rule is the one to use there. For two
`WF`, `Balanced` threads with no re-acquire, a vector with an unfinished thread has no
enabled thread iff both threads are at acquires of locks that the other holds. A
legal vector need not be reached: the 17-state pair has 18 legal vectors. The module
states no space or time bound; the two leaves add 27 exact axiom guards.

`LockSys` makes every lock program a vector system of `Cubes`, with no side condition on
the words: a vector is legal when the positions are inside the words, each prefix can be
executed by its thread alone, and the held sets are pairwise disjoint. At every legal
vector the grid step is the legal unit step (`enabled_iff_lockSys`), grid reachability is
`Reached` (`gReach_iff_reached`), and a reachable stuck state is a reached dead vector with
an unfinished thread (`stuck_iff_dead`); so any search that selects a source set after
every selected run decides deadlock (`deadlockFree_iff_selected_locks`), and for `WF` words
with no re-acquire so does any closed selection (`deadlockFree_iff_closed`). Legality is
a conjunction of conditions on one and two threads, so the count, least common
extensions, greatest common prefixes and the least-run test hold for every lock program
(`I2_lockSys`, `hasJoins_lockSys`, `hasMeets_lockSys`, `I3_lockSys`). It is the one module
of `Deadlock` that imports `Cubes`, which imports nothing from `Deadlock`; it adds 27 exact
axiom guards.

`SupersequenceClique` removes the last published premise from the hardness chain. For
r classes of m + 1 vertices and a decidable relation, it writes r class strings and
one template over two letters and prescribes both letter counts. A vertex word has one
more one than there are vertices, with a zero behind the one of every vertex that
shares the class or is not adjacent; a class string repeats its vertex words R times
with long runs of zeros between them; the template alternates m full slots and one
pure slot. The template has exactly the prescribed ones, so a witness is the template
with Q more zeros. One vertex in each class, pairwise adjacent, gives the witness that
puts a zero at every vertex not chosen in each pure slot: class i embeds with a shift
that brings its chosen vertex onto the pure slots. Conversely a run of separator zeros
cannot fit inside a slot, so along a class string all but 2m slots carry a vertex
word gap by gap, all but 2rm pure slots carry one of every class, and each of those
needs rm + 1 zeros beyond the template unless the vertices are pairwise adjacent; R
is large enough that this exceeds Q. Hence the classes have such a choice iff the
r + 3 supersequence scripts over 2r + 7 locks reach a stuck state
(`stuck_scripts_iff_clique`), iff at least r + 3 copies of one word over 3r + 10 locks
do (`stuck_oneWord_iff_clique`). Every string has at most (2n + 1 + h) d letters with
n = r (m + 1), R = 2n² + 2n + 1, d = R (m + 1) + m, Q = Rrm and h = n + Q + 1. The
module formalizes no complexity class: with the W[1]-hardness of partitioned clique,
which is standard and outside Lean, this is the correctness of a many-one reduction
that answers the hardness half of Q366.

`IllFormed` answers Q415. A release of a lock that the thread does not hold never
fires, so a program that is not `WF` cannot finish and, with finitely many threads,
reaches a stuck state. Its guarded word is not `WF` either, so
`IllFormed.stuck_copies_iff` states guarded concatenation for `Balanced` programs
with no `WF` premise. The answer is degenerate and says nothing about the window
pull-back, which still needs `WF`. The same case split removes `WF` from the
lock-count cutoff of guarded concatenation (`IllFormed.stuck_copies_iff_of_min_le`)
and from the projection cutoff (`IllFormed.stuck_reachable_iff_exists_projection`):
the thread of an unheld release is a projection of size one. The cutoff by used
locks keeps `WF`: the thread `-A` reaches a stuck state and acquires no lock
(`IllFormedExamples.used_needs_wf`).

`Clone` reduces two threads to words that acquire each lock at most once. A word may
hold one lock in several intervals; each acquire opens one. The expansion gives every
pair of intervals of one lock, one from each word, a clone of that lock, and each
interval a private clone. An acquire becomes a block of acquires of the bundle of its
interval, and a release becomes a block of releases of the bundle of the interval
that it closes. Two bundles of one thread are disjoint; two bundles of one lock, one
in each thread, meet in exactly the clone of that pair of acquires; bundles of
different locks are disjoint. `Clone.stuck_expandWith_iff`: for `WF` programs with no
re-acquire and every order of the clones inside the blocks, the expanded program
reaches a stuck state iff the original program does. The projection takes an acquire
to have happened at the end of its block and a release at the first release of its
block (`proj_of_gReach`, `sink_proj`); in the other direction the expanded program
follows the original block by block, and from the image of a stuck vector no waiting
thread can end its block (`gReach_start`, `sink_expand`). `Clone.stuck_expand_iff`
states the equivalence for the canonical order with `NoReacquire` as its only
premise: the expansion of a program that is not `WF` is not `WF`. `Balanced` is not a
premise. `Clone.expand_class`: the expansion acquires each clone at most once in each
word, has no re-acquire, and is `WF` and `Balanced` when the original program is.
`Clone.length_expand_le`: an expanded word has at most
`(P t).length * ((P (!t)).length + 1)` operations, with no premise. So the two-thread
question for words with no re-acquire is the two-thread question for acquire-once
words, as the report states on paper; no complexity class is formalized. The
construction pairs the intervals of two words; for three threads the pairwise form with
cyclic block orders reaches a spurious stuck state (`CloneOrderedExamples.pairwise_stuck`).
`CloneExamples.noReacquire_needed` shows that `NoReacquire` is needed. The two leaves
add 60 exact axiom guards, and `IllFormed` and `IllFormedExamples` gain three.

`CloneOrdered` extends `Clone` to any finite, linearly ordered type of threads (register
Q413; the paper argument is packet, Theorem R5). A clone of a lock is private to one
acquire or shared by two acquires of that lock in different threads. `Layout P r A R`: each
acquire block lists its bundle once, strictly increasing in one common rank `r` of the
clones, and each release block lists the bundle that it closes, in any order.
`CloneOrdered.stuck_expandWith_iff`: for `WF` programs with no re-acquire and every such
layout, the expanded program reaches a stuck state iff the original program does. The
projection takes an acquire at the end of its block and a release at its first release
(`proj_of_gReach`). At a reached expanded vector with no enabled thread, a waiting thread
is blocked on a clone whose holder either holds the lock or waits inside a block of the same
lock at a clone of larger rank; ranks are bounded, so the chain ends at a holder of the
lock (`sink_proj`). Only this step uses the order. From the image of a reached stuck vector no
waiting thread can end its block, since the holder of its lock keeps their shared clone
(`gReach_start`, `sink_expand`). `CloneOrdered.stuck_expand_iff` states the equivalence for
the canonical rank (private clones first, then shared clones by the positions of their
acquires) with `NoReacquire` as its only premise; `Balanced` is not needed.
`CloneOrdered.expand_class`: for a program with no re-acquire, the expansion acquires each
clone at most once in each word, has no re-acquire, and is `WF` and `Balanced` when the
original program is. So for every finite, linearly ordered type of threads the question for
words with no re-acquire is the question for acquire-once words; no complexity class is
formalized. `CloneOrderedExamples.order_needed`: the cyclic order with private clones lists
the bundles, admits no common rank, and reaches a stuck state that three copies of `+a -a`
do not reach, so the order cannot be dropped for three threads. For two threads
`Clone.stuck_expandWith_iff` is stronger: it allows every order. The two leaves add 51
exact axiom guards.

`Hull` reads stuck reachability of two acquire-once words off one hull (register Q414;
the hull and the avoidance argument follow packet, Theorem R4; the single-source
lemma and the local test were deduced for this module). `Box P a` holds
the vectors at which both threads hold `a`; a grid vector is legal iff it is in no box
(`legal_iff`). `InMax P a b` is the set of coordinatewise maxima of a point of the box of
`a` and a point of the box of `b`. `Tied P` is the least equivalence in which two tied
pairs whose maximum sets meet tie their first locks, and `Hne P` is the union of the
maximum sets of tied pairs. `Hull.stuck_iff_hull`: for two `WF` words that acquire each
lock at most once, a stuck state is reachable iff some grid vector outside `Hne` has an
unfinished thread and every step of an unfinished thread from it enters `Hne`. Three
facts carry the proof. `hne_of_west_south`, with no premise on the words: a grid vector
whose west and south neighbours are in `Hne` is in `Hne`, since otherwise one operation
would be both an acquire and a release; so for `WF` words with no re-acquire every grid
vector outside `Hne` is reached (`gReach_of_not_hne`). `not_hne_of_run`, for words that
acquire each lock at most once: no vector on a run from the root to the final vector is in
`Hne`; a box has no points on both weak sides of such a run (`not_opp_self`, the one use of
convexity of holding positions, `holds_convex`), and tied locks are not on opposite sides
(`tied_not_opp`). `not_hne_near`, under the same premise: a legal vector at most one unit
above each coordinate of a vector of a complete run is outside `Hne`. `AcquireOnce` gives
`NoReacquire`; `Balanced` is not a premise. Not claimed: a decision procedure or a space
bound (`Hne` is an inductive closure), the south-west hull and the hull difference of
Theorem R4, more than two threads. The two leaves add 35 exact axiom guards.

`Walk` reads stuck reachability off the basin of a priority walk, for any finite type of
threads. Fix a list `ord` of the threads. `Walk.walk` advances the first thread of `ord`
that is enabled by one operation, and stays where none is. `Walk.Basin P ord k` holds when
some iterate of the walk from `k` is the final vector, and `Walk.Inside` is reachability by
moves whose two ends lie in the basin. Each move lowers the remaining length by exactly one
(`rem_step`), so the walk of `rem P k` steps decides the basin (`basin_iff_walk`, read by
the `Decidable` instance), and the basin lies inside the words (`Basin.le_length`). A vector
of the basin other than the final vector has its walk successor in the basin, so the final
vector is the only vector of the basin with no move into the basin (`basin_sink_iff`).
`Walk.stuck_iff_basin`: when every thread is in `ord`, a stuck state is reachable iff the
origin is outside the basin, or some move leaves the basin from a vector that the origin
reaches inside the basin. A reached vector with an unfinished thread and no enabled thread
is outside the basin, so a path to it from an origin in the basin has a move out of the
basin; conversely, from a reached vector outside the basin the walk stops at such a vector
(`grid_stuck_iff_basin`). There is no premise on the words. The premise on `ord` cannot be
dropped: with `ord = [0]`, the empty word beside `+A -A` has the origin outside the basin
and reaches no stuck state. For two threads a move goes east or north by one
(`step_two_iff`), and `Walk.stuck_iff_basin_two` is the east-first form.
`WalkExamples.guarded_exit` shows that the exit must be reached inside the basin: a
deadlock-free pair has a move out of the basin from an unreached vector. Not claimed: a
space or time bound, a decision procedure for `Inside`, and that the origin is in the basin
for `WF`, `Balanced` words with no re-acquire. The logspace reading for two threads is a
paper statement, not a Lean theorem: the basin with its moves is a planar DAG whose only
sink is the final vector; reversing its moves gives one source, and reachability between
two vertices of a planar DAG with one source is in deterministic logspace (Allender,
Barrington, Chakraborty, Datta and Roy, 2009, Theorem 38). The two leaves add 23 exact axiom guards.

`Fill` completes the grid instead of cutting out a basin (register O127; the report and
intake). `Fill.FillStep P ord` is a move of the grid or, at a vector with no enabled thread,
the added move of the first thread of `ord` that is unfinished there. Every move advances one
unfinished thread by one operation (`fill_unit`), so for two threads it goes east or north by
one, and it lowers `Walk.rem` by exactly one (`rem_fill`), so the completed grid is acyclic.
When every thread is in `ord`, a vector inside the words has no move iff it is the final vector
(`fill_sink_iff`); neither premise can be dropped, and both instances are pinned in the
section `Examples` of the leaf. `Fill.stuck_iff_fill`: for every list, a stuck state is
reachable iff the completed grid reaches, from the origin, a vector with an unfinished thread
and no enabled thread; `grid_stuck_iff_fill` is the grid form. A path of the completed grid is
a path of the grid, or the tail of its first added move is such a vector, reached by moves of
the grid; it need not be the end of the path. There is no premise on the words, and only
`rem_fill` assumes a finite type of threads (`hord` forces one in `fill_sink_iff`). This is a
second route to the conclusion of `Walk.stuck_iff_basin`, without the walk and its basin. Not
claimed: that the added moves are lock operations (they may enter vectors that are not legal),
that the completed grid decides whether one given sink is reached (for `+A` beside `+A +A` it
reaches a vector with no enabled thread that the grid does not reach), and any space or time
bound or decision procedure. The logspace reading for two threads is again a paper statement:
the completed grid on the box of the words has moves of the planar grid as its edges, is
acyclic and has the final vector as its only sink, so after reversing its moves it is a planar
DAG with one source (Allender et al. 2009, Theorem 38). The leaf adds 5 exact axiom guards.

`Exclusion` is the converse of the grid reading (Q449). A `Maze` gives each thread a word of
partners: step `s` of thread `i` raises the counter that `i` keeps against `(steps i)[s]`, and
`bad i j p q` excludes the pair of values, `i` at `p` against `j` and `j` at `q` against `i`.
Exclusion is symmetric, and a counter at zero or at its last value excludes nothing. A coarse
step is enabled iff the one pair it changes is not excluded (`CEnabled`, `CStep`, `CReach`),
and a dead end has an unfinished thread and no enabled thread (`DeadEnd`). `realize` uses one
lock per excluded pair in range (`key`): the block of a step acquires the locks of the new value
in increasing partner value, then releases those of the old value. The words are well formed,
balanced and acquire no lock twice (`wf_realize`, `balanced_realize`, `noReacquire_realize`),
and every lock names the two threads that use it (`key_mem_word`). A word has at most
`(M.steps i).length * (2 * (B + 1))` operations when no word names `i` more than `B` times
(`length_word_le`), and each of its operations acquires or releases the key of an excluded
pair (`mem_word`). The block layer is public for consumers: the block `blk` of a step (its
`acqs`, then its `rels`, empty past the end of the word), the prefix `pre` of the first
blocks, `gate` and `Commit`; `gReach_pre` replays a coarse run at block boundaries, and
`cReach_commit_cap` reads a fine run as its committed coarse vector, capped at any `c` within
which every thread stays. `Exclusion.stuck_iff_deadEnd`: over a finite thread type, a stuck
state of the lock program is reachable iff the maze reaches a dead end;
`grid_stuck_iff_deadEnd` is the grid form. The proof commits the leading blocks whose acquires
are complete; because acquisition is sorted by the partner's value, a blocked acquire of the
next value is held by the partner at its committed value, so the coarse step is disabled.
Finiteness cannot be dropped: over `ℕ`, two deadlocked threads beside infinitely many pairs
with empty words give a stuck vector, while a dead end would have to finish infinitely many
threads; that instance is not pinned. `M.restrict S` is the maze of the threads in `S`: a
thread outside `S` has the empty word, a thread in `S` keeps its steps against partners in
`S`, and only pairs of threads in `S` exclude. Over a finite thread type every maze reaches its
final vector, the threads running one after another (`cReach_top`), and a reachable dead end of
a restriction gives a reachable dead end of the maze at which every thread outside `S` has
finished (`deadEnd_of_restrict`); so the lock program of the maze reaches a stuck state as soon
as the restriction to some set of threads reaches a dead end (`stuck_of_restrict`). The
projection `Maze.proj` maps reachable vectors of the maze to reachable vectors of the
restriction (`cReach_proj`), and over a finite thread type onto them
(`cReach_restrict_iff`). Not claimed: a step that changes a thread against two partners at
once (acquired plane by plane, it can hold one plane while it waits in the other), a lock count
(every lock is the key of an excluded pair in range, but no count is stated), and anything
about a Rust source program. `ExclusionExamples.cross_stuck` realizes the crossed pairs (1, 2)
and (2, 1) of two threads as `+A +B -A -B` beside `+B +A -B -A`, and `single_free` shows that
one excluded pair gives no dead end. `ExclusionKnot` shows that the pair restrictions do not
decide a dead end of three threads. In `knot`, the three pairs (3, 3) block the vector
`knotAt`; the other eight pairs force a cyclic order of steps, so the knot does not reach
`knotAt` (`knot_unreachable`), although every pair restriction reaches its projection of it
(`knot_pairs`), and it reaches no dead end (`knot_free`). Not claimed: anything about
complexity, or that such mazes compose (Q449). `ExclusionPlane` treats three threads of which
threads `0` and `2` exclude nothing. Then a vector of the box is reached iff the restrictions to
`{0, 1}` and `{1, 2}` reach its projections (`cReach_iff_of_empty`), and the maze reaches a dead
end iff one of the two restrictions does (`deadEnd_iff_of_empty`; register O151, the
packet). The box hypothesis cannot be dropped, since past the end of a word a projection no
longer moves; that instance is not pinned. Not claimed: anything about three nonempty planes or
more than three threads. `ExclusionBoundary` reads maze reachability on the lock words.
`boundary M i t` counts the letters in the first `t` blocks of thread `i`. The boundary of a
reached vector is reached (`gReach_boundary`), and over a finite thread type the converse holds
for every vector inside the words, with no condition on the next blocks
(`cReach_of_gReach_boundary`, `cReach_iff_gReach_boundary`; register O148, the intake).
`transfer_of_free` adds deadlock freedom for a maze that reaches no dead end. Finiteness cannot
be dropped from the converse; that instance is not pinned. Not claimed: positions inside a
block, and any reduction (O149). The five leaves add 38 exact axiom guards.

`RunClasses` reads runs up to exchange in a system with pairwise conflicts (O183, Q498). A `Sys`
gives, for each pair of threads, the open pairs of positions; a vector is `Legal` iff the
positions of every two distinct threads are open, a run (`IsRun`) is a word of thread names whose
every prefix has a legal vector, and `Flip` exchanges two adjacent steps of different threads
between two runs. `First r i j p q` says that `r` takes `i` beyond `p` while `j` is still below
`q`. Two runs with the same steps are joined by flips iff they pass every closed pair on the same
side (`flips_iff_sameSides`). `RunClassesMaze` gives the pairwise system `ofMaze M` of an
exclusion maze on positions: a vector is reached iff it is the vector of a run inside the words
(`cReach_iff_isRun`). `RunCount` counts: `classes S t` is the number of flip classes of runs to
`t`, one at a legal origin (`classes_zero`) and none at an illegal vector
(`classes_of_not_legal`); for `t ≠ 0` over a finite thread type it is the alternating sum, over
the nonempty thread sets `A` whose cube below `t` is legal (`Cube`), of `classes S (down t A)`
(`classes_rec`), with no topology. `RunCountEnd` and `RunCountMap` hold the word-level steps.
The linear-extension form of the classification holds for every stably concurrent automaton
(Bracho, Droste and Kuske, TCS 174 (1997), Cor. 4.9; Droste and Kuske, CSL 1995, LNCS 1092,
Thm. 6), and a system with pairwise conflicts is stably concurrent; the side form is ours and
holds for pairwise conflicts only. `classes_rec` is reached from Abbes's endpoint inversion for
trace actions (Discrete Event Dynamic Systems 29 (2019), Thm. 5.10) through occurrence letters.
Not claimed: least runs, complexity, lock programs on positions, and anything about a semaphore
of capacity two, which breaks the side form and the recursion. The five leaves add 27 exact
axiom guards.

`Classes` measures the growth of the contextual classes that `Ratchet` shows to be
infinite already over three locks (Q393). Two words are equivalent when every
balanced context gives the same stuck reachability with either. In the supersequence
scripts whose strings are all x and whose counts are the letter counts of x, the
follower of x reaches a stuck state, and the follower of any string that is not a
subsequence of x reaches none. So followers of distinct strings are separated, by
contexts that are `WF`, `Balanced` and free of re-acquires. Over nine locks the 2 ^ N
binary strings of length N give that many classes among words of 4N + 6 operations:
the number of classes is exponential in the word length there. The unary family over
five locks restates the `Ratchet` result with more locks and adds nothing to the lock
count. The six leaves add 118 exact axiom guards.

`Depth2` gives the exact verdict for scripts made of blocks of at most two locks:
each block is `+a -a` or `+a +b -b -a` with a ≠ b. These scripts are `WF`,
`Balanced` and nested. The general depth-two block is treated by `Depth2Blocks`
with the held-before graph; the adjacent-acquire `lockGraph` is sound but incomplete
there (`miss_pin`). The lock graph has an edge a → b of colour t
when thread t acquires b directly after a. In a reachable state, a waiting thread that holds a lock holds
exactly one, and that lock and the awaited lock are an edge of its colour. A stuck
state is reachable exactly when the lock graph has a rainbow cycle: a simple directed
cycle with distinct colours. Every coloured digraph without loops is the lock graph
of a depth-two program with one thread per colour. A dynamic programme over colour
subsets decides rainbow cycles; it is exponential in the number of colours only.
At depth three the equivalence fails: a waiting thread can hold two locks.

`Deadlock.Transfer` gives a directional law over the same final designation.
Every reachable protocol endpoint has a reachable related script witness.
Blocking reflection and finality reflection apply to that same witness at
every reachable related pair. Protocol and script labels may differ. This
endpoint law needs neither bisimulation nor trace correspondence, and makes
no termination claim.

`ReceiptScripts`, `ReceiptSuffix` and `ReceiptRelation` restrict that boundary
to a closed suffix whose authenticated receipt evidence is already resident.
Every missing receipt has a specified local commitment step; reservation and
body releases are separate local operations. The finite scripts preserve
their distinct owners from a proved acquire prefix. A canonical subset witness
finishes each committed producer, consumes the longest completed initial
prefix, and leaves later completed producers unconsumed. Receipt order is
independent of the aggregate's ghost join order.

Duplicate notifications remain identity steps in the full model. The explicit
service relation excludes them when classifying useful blockage, so polling
cannot make that certificate vacuous. Script finality requires receipt
completion and both actual modeled releases. Evidence residency, native entry
ownership, independent dispatch and native release availability remain
integration obligations. Network arrival, refusal, cancellation, restoration,
epoch changes and fair termination are outside this suffix.

`Minerva.Verification.KripkeJoinTransfer` connects actual generated constructor
and order-checker returns to the directional law. Its constructor completion
direction starts from bounded well-formed inputs. The generated-call controls
construct and check the zero- and two-receipt families, then use the same
canonical witness for the service certificate. The mathematical family is
parameterized by every finite receipt count; the actual constructor separately
limits threads to 64, hence this layout permits at most 31 remote receipts.
Generated return existence does not establish native allocation success.
No public Rust seam or native protocol guarantee is introduced.

`JoinProtocol` expresses that same coordination pattern in the existing scoped
syntax, with distinct private mutex and completion origins. The parent-first
acquire reaches two unmatched inputs and is stuck under `TokensOnly`. Releasing
before joining has a proved five-step final terminal completion. Its remaining
free mutex token reads as blocked, while both join offers have retired. Every
execution of either admitted source consumes the completion at most once.
The repair theorem is one successful schedule, not universal deadlock freedom
of that scoped source. `JoinExamples.released_join_deadlockFree` separately
proves the model's repaired scripts deadlock free across every interleaving.

`JoinEncoding` gives a general correspondence for finite mutex/join scripts.
The resource sum `Fin k ⊕ Fin m` separates mutex channels from thread completion
channels even when their local indices coincide. An acquire consumes a mutex
token, a release silently returns it, and a join consumes its target's completion.
An empty thread exposes its completion at the root; a running thread exposes it
in its last operation's continuation. There is no extra completion step.
`Represents` partitions active closures into running heads, free mutex tokens
and unspent completions, and requires `Tracks` and `JoinedFinished`.

`Represents.forward` and `Represents.backward` match one physical step in each
direction. With valid releases (`WF`) and injective resource origins, they give
a strong bisimulation after labels are erased. Related states agree on finality
under `TokensOnly`, stuckness and deadlock freedom. Neither `Balanced` nor
`JoinLinear` is needed for correspondence: repeated and competing consumers
remain represented and are refused after one consumption. Invalid releases are
an explicit boundary: the model can be stuck while the syntax can silently
return an unowned mutex token.

The finite-root equivalences transfer universal deadlock freedom of the
release-before-join repair to the encoded process. `JoinEncodingLaws` carries
executions in both directions and, with `WF`, `Balanced` and `JoinLinear`, makes
encoded deadlock freedom equivalent to absence of a reachable mixed wait cycle.
Every reachable stuck encoded state then represents a reachable mixed cycle.
`JoinEncodingSource` establishes unique prefixes and restriction origins for
every script family without those behavioral premises. Three output residues
separate initial tokens, returned tokens and completions; the source inherits
prefix/origin conservation, consumed-prefix uniqueness, run length, freshness
and known-name laws.

`JoinSites` retains every actual join occurrence with its caller, operation
position and target. Positions count acquires and releases too. Sites are
unique independently of policy; their targets are unique exactly when
`JoinLinear` holds. `JoinCompletionAdmission` derives the protected profile
from those sites, retaining repeated targets for rejection. Its checker accepts
exactly `JoinLinear` script families. Unjoined completions require no consumer.
The proof checks dormant continuations and resolves reversed binder coordinates
to resource origins. Completion admission does not establish `WF` or progress.

`JoinCompletionState` recovers designated producer association from checked
subjects even though `Represents` forgets occurrence IDs. For an actual raw
source path, producer retirement and one designated rendezvous agree with the
target's joined flag; retirement implies its script is finished. Collection
means all declared consumers have retired and permits unjoined final tokens.
`JoinCompletionExamples` checks empty profiles, duplicate and competing joins,
kind-separated numeric IDs, operation positions, binder resolution and guarded
nonprogress. Examples stay outside public umbrella imports.

This correspondence relates two models. There is still no source extractor for
joins or interpretation of native spawning, `JoinHandle` movement, panic,
unwinding or OS wait semantics.

The executable finite script model in `minerva/src/deadlock/join.rs` is related to
`Join.system` by `Minerva.Verification.KripkeJoin`. Validation gives finite
mutex/thread indices, and decoding requires the generated state invariant;
positions, holders and spent completions all participate in the exact
bisimulation. `KripkeJoinAdmission` derives `WF` and exact balance and
join-linearity policies from the generated constructor. `KripkeJoinVerdicts`
carries actual bounded explorer results to both the scripts and their scoped
encoding: `Complete` gives deadlock freedom, while `Stuck` retains the decoded
trace endpoint and realizes a reachable stuck scoped state. A mixed wait cycle
at that endpoint additionally requires recorded balanced guards and linear
joins. The claim boundary remains the executable script model.

`KripkeJoinCompletion` relates the recorded optional linearity policy to the
same completion checker. Admitted raw paths preserve checked subjects, known
names, exact frontier/suspended/retired budgets and at-most-once designated
rendezvous. Retirement agrees with the represented generated joined bitmap.
Constructor acceptance and verdict conditions retain their existing contracts.

The bounded Kripke explorer's terminal verdict at the generated code is related
to this vocabulary in `Minerva.Verification.KripkeDeadlock`. Over a
`Kripke.Designated` system, `complete_deadlockFree` gives `DeadlockFree` at every
declared root, `stuck_not_deadlockFree` gives a reachable `Stuck` state, and
`complete_hasFinalCompletion` gives the progress reading under `MustComplete`.
`cycle_deadlockFree` is one instance, the Petri cycle under `NoTerminal`. The
root, step, and designation laws stay premises of the caller.

The lock-program model of `minerva/src/deadlock.rs` is exact against `Locks.system` in
`Minerva.Verification.KripkeLocks`, with threads `Fin n` and locks `u16`. Over
encoded states, one model step is one lock-system step of the same thread
(`step_iff`, `bisimulation`). For programs that `Programs::new` accepts, a
`Complete` run gives `DeadlockFree` at the root (`complete_deadlockFree`). A
`Stuck` run gives a reachable stuck state, and under `Balanced` a wait-for cycle
at that state (`stuck_reachable`). The constructor accepts only `WF` programs
(`validate_wf`), and its balance record is exactly `Balanced`
(`balanced_iff`). A passing `check_order` gives `DeadlockFree` with no
exploration (`ordered_deadlockFree`), and each refusal names a reason that holds
(`order_refusal_sound`). The model is of lock programs, not of Rust source. A
partial deadlock is reported only as the stuck state that it leads to. The
explored state space grows with the product of the program lengths.
`Minerva.Verification.KripkeLocksDiagnosis` reads `diagnose`: a returned cycle is
a `WaitCycle` of the decoded state (`diagnose_cycle`), a returned leak refutes
`Balanced` at a reachable state (`diagnose_leak_unbalanced`), and at a reachable
stuck state `diagnose` returns a diagnosis (`diagnose_complete`).
`Minerva.Verification.KripkeLocksCertificate` makes a cycle a certificate: a list
of wait edges closed under the generated wait reading is a `WaitCycle` of the
decoded state (`closed_waitCycle`), with no premise on the program set. Every
cycle that `diagnose` returns is closed (`diagnose_closed`, `waitCycle_sound`).
At a reachable state, a closed list gives a partial deadlock
(`closed_never_final`).

`Deadlock.Cut` reads the test adapter `cut` of `minerva/src/kripke_fixtures/locks.rs`.
The adapter ends each thread after its first acquire of a lock that it holds.
`trunc` cuts each remaining program from the locks that its thread holds. It is
a step-for-step map of the lock system (`fire_trunc`), so the reachable states
of the cut program are the truncations of the reachable states of the original
program (`cut_reach_iff`, injective by `trunc_injOn`). Stuck reachability,
deadlock freedom and wait-for edges agree (`cut_stuck_iff`,
`deadlockFree_cut_iff`, `waitCycle_trunc_iff`). No thread passes its cut point
(`reach_prefix`), and a thread at its cut point waits for itself
(`cutPoint_selfWait`). The verdict needs `WF` of the cut program only, and
balance only of the threads without a cut (`stuck_waitCycle_cut`,
`deadlockFree_iff_no_waitCycle_cut`). The `reenter` fixture is not `WF` under the
set reading, and its cut is.

`Encoding` puts lock programs into the scoped calculus. A lock is a restricted
channel, and a free lock is a pending output of one token on it. `acquire l` is
an input on `l`. `release l` is a silent step that puts the token back in
parallel and continues, so a release never waits for a partner. The fragment
has no replication: the releasing thread supplies the token again. Exposure
allocates the restrictions without a step, so the encoded root is related to
`Locks.root` with no preliminary steps (`represents_encode`).

The designation is `TokensOnly`: every active closure is a pending output with
no continuation. Finished readiness cannot be the designation, because the
tokens of a finished system stay active and the state reads as blocked. A state
is stuck under `TokensOnly` exactly when it is blocked and not `TokensOnly`
(`stuck_iff_blocked`). Related states agree on the designations (`final_iff`).

The labels differ: a lock step names a thread, a scoped step names occurrences.
The bisimulation therefore compares the systems with erased labels;
`relabel_deadlockFree_iff` in `Deadlock.Relabel` removes them again. A token does
not record its holder, and a silent release is always enabled. `Represents`
therefore carries `Locks.Tracks`. Each lock step gives a scoped step with no
premise (`Represents.forward`). The converse needs `WF` and injective lock
channels (`Represents.backward`). For `WF` programs, the lock system is
deadlock free from `Locks.root` exactly when the encoded process is deadlock
free under `TokensOnly` (`deadlockFree_encode_iff`). This relates two models; it
makes no claim about Rust source.

`EncodingLaws` carries the lock results to encoded processes. The lock order law
gives deadlock freedom of the encoded process (`encode_deadlockFree_of_ordered`).
For `WF` and `Balanced` programs, the encoded process is deadlock free exactly
when no reachable lock state has a wait-for cycle, and each reachable stuck
encoded state represents a reachable lock state with such a cycle
(`encode_stuck_waitCycle`). In a final state of a `Balanced` system every lock is
free and its token stays active, so with a lock the encoded state is blocked
(`final_blocked`). Under finished readiness no encoded `WF` and `Balanced` system
with a lock is deadlock free (`encode_not_deadlockFree_finished`). Both premises
are needed. A leaked guard consumes its token and keeps its lock, so the final
state can be empty and read as finished; with no lock, no token remains either.
In both cases a final state in which every lock is held reads as finished
(`finished_of_final_held`). `TokensOnly` and deadlock freedom under it transport
along origin renaming and along the structural substitution relation, so the
results hold for every renaming of the lock channels.

`EncodingSource` makes `encode P` a `Source`. Inputs and silent steps have the
identity `Nat.pair t p` for thread `t` and position `p`. A release token has the
output identity `2 * Nat.pair t p + 1`, and the initial token of lock `l` has
`2 * l`. The prefix kinds are distinct, thread indices and positions are
distinct, `Nat.pair` is injective, and the two token families differ in parity,
so the identities are unique (`encode_prefixes_nodup`). The restriction origins
are the lock origins, each once. The lane's run invariants then hold for every
encoded run: unique remaining prefixes, a length bound, fresh allocation, and
known names (`encode_run_invariants`, `encode_run_length`, `encode_run_fresh`,
`encode_run_known`).

The exhibits show that each choice is necessary. Without `WF`, the lock root of
a thread that releases a lock it does not hold is stuck, but its encoded root has
a silent release, so no bisimulation relates the roots. With `release` as an
output prefix, a deadlock-free program is stuck after its first acquire: the
output waits for a partner that never comes.

Owed:

1. Branches and loops, calls under a held guard, locks behind `Arc`, in fields,
   or passed as parameters, and a proof of the reading. The first profile,
   `static-mutex-straight-line-v1`, reads local `static` mutexes in
   straight-line entry functions (`minerva/src/deadlock/mod.adoc`).
2. `try_lock`, poisoning, `RwLock`, `Condvar`, and channel receive.

## Dependency boundary

Process modules may import each other, Lean, Mathlib, `Minerva.Transition`,
and exactly four legacy
transition foundations: `MinervaOrder.Spine`, `SpineOutcomes`, `SpineRelabel`,
and `SpineProgress`. Those four foundations may use Lean, Mathlib and one another,
but may not import process modules or the new transition subject. Checking both sides prevents a permitted
foundation from concealing a dependency on another mathematical subject.

`verify-lean.sh` checks every process source, including modules omitted from
public roots. Arbitrary legacy semantics, experiments, generated models, and
verification adapters are forbidden. Runtime correspondence belongs under
`Minerva.Verification`; cross-model interpretations belong under
`Minerva.Integration`. New generic transition theory belongs under
`Minerva.Transition`, not in this process directory.

The completion boundary has exact leaf and direct-import enrollment. Admission
uses `Basic`; safety uses admission; semantic subject safety uses safety and
`Offers`; the ledger uses semantics, `Substitution`, `Support` and `Zipper`.
Its examples use the ledger and `AssemblyInstantiation`. Flow admission uses
conservative admission and Mathlib's finite-set deduplication; flow preservation
uses flow admission and semantic subject safety. Flow examples use preservation
and the existing serial core. Diagnostic evidence uses flow admission and
Mathlib's finite-set sorting. Validation imports only that evidence; its controls
use validation, flow preservation and the serial core.
Crossing bounds use flow preservation and `Zipper`.
The serial core uses
`Assembly`, `Handoff` and the ledger; serial examples use that core. Serial flow
uses validation and the serial core; its examples use serial flow, crossing bounds
and the serial core. The existing
`Minerva.Process.*` build glob includes every completion leaf, and examples stay
outside public roots.

The receipt family and the generated transfer controls also have exact leaf
and direct-import enrollment. Their examples remain outside public roots.
The deadlock and Kripke correspondence inventories record measured axiom guards.

The six former `MinervaOrder.ScopedSource*` modules are physically moved here.
Both module paths and declarations deliberately change; there are no forwarding
modules or theorem aliases. Reduction rules, theorem statements modulo names,
and axiom sets are preserved. The scoped guard inventory moves with its proofs,
and proof hygiene checks every public theorem in the process tree.

From `proofs/`:

```sh
./verify-lean.sh MinervaProcess
```

Next migration: move the four generic transition foundations into their owning
namespace and remove the legacy exception. Do not move all `Spine*` modules
as a batch: some depend on domain-specific publication and history models.
`OpenInteraction` is a separate interaction model, not part of scoped syntax.
