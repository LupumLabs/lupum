# Quiver correspondence

This boundary proves partial correctness of actual `ClosedView::new`, root
admission, action collection and `interpret_word` selected into canonical `Kripke.Types` and
`Kripke.Funs`.
It also lifts every finite enumerated model path from a represented start into
the exact admitted view, including paths from an actually selected root.
Bounded lifted paths return actual generated executions when their visited
comparisons answer normally and accept.
Stopping proofs construct separately executed and calibrated common prefixes.
It also connects actual index-based terminal classification to admitted and rooted states.
It states a conditional identity contract for the separate native arbitrary-path
interpreter. It depends on Aeneas,
the generated functions, the spine's labelled paths, `Kripke.Semantics`, and the
existing dependent Result adapter. The numeric terminal entry is crate-private;
the existing vertex-taking method retains its behavior.

- `Basic` supplies success-only loop induction. Failure and divergence establish
  no successful-result obligation.
- `Collection` proves that successful generated action collection reconstructs
  the entire observed array as `actions.map some`, preserving order and repeated
  equal actions. The output length is exactly the generator count. It uses the
  shared owned-array model and needs no equality law, callback totality or Clone.
- `CollectionExamples` checks empty collection, ordered repeated actions and
  the first unobserved occurrence's exact index and slot. It stays outside the
  public umbrella.
- `CollectionCompletion` gives actual collection return existence from a fully
  observed array. Finite suffix induction preserves action order and repeats
  and proves enumeration and vector append bounds.
- `Matching` proves that successful source/slot matching selects one unique
  numeric occurrence. Missing and repeated refusals provide no-match and
  two-distinct-match evidence, respectively. No model callback or equality law
  is needed.
- `Row` retains sound observed actions and their open earlier-slot prefixes.
  Successful admission reaches a genuine first end within the inspection budget.
  Its matched-prefix invariant covers every enabled slot with a unique numeric
  source/slot occurrence. `admit_row_evidence` supplies all three facts through
  the same loop proof; `admit_row_success` retains its earlier interface.
  Accepted false state-inequality answers require `NeAcceptSound`; true equality
  soundness alone does not constrain Rust's overridable `ne` method.
  An explicit default-method equation derives this premise from `EqSound`.
- `MatchingCompletion` makes a supplied unique source/slot occurrence return
  from the actual numeric matcher. `QuiverCompletion` makes in-range incidence
  endpoints return the exact arrays with the constructor's zero identity byte.
- `RowCompletion` executes a complete admitted row within its first-end budget.
  `AdmissionComparisons` requires normal false self-inequality only at represented
  targets. The row fills its own cache positions and preserves all other incoming
  observations, without an incoming soundness or global callback-totality premise.
- `Admission` composes actual incidence validation, row admission and collection.
  Success retains all inputs and supplies `AdmissionWitness` for the exact view.
  It derives `WordOpen` from that witness and connects successful interpretation
  to the enumerated system. `EnabledCoverage` recovers the exact cached action
  and target for every enabled slot in each supplied numeric row. Absence of
  outgoing incidences at that vertex is equivalent to enumerated terminality.
  `certify_view` attaches the proof while preserving
  every generated normal refusal, outer failure and divergence branch.
- `AdmissionCompletion` composes the actual incidence, row and collection returns.
  A supplied `AdmissionWitness` and finite target comparison readiness construct
  the view with its semantic payloads retained and its quiver byte normalized to
  zero. The zero-byte corollary returns the supplied view exactly. Its bounded
  model-path theorem constructs the view and executes on that same returned carrier.
- `AdmissionCompletionExamples` uses direct semantic witnesses for empty and
  equal-labelled presentations, including a disabled-slot gap and repeated
  actions. It checks byte normalization, constructed bounded execution, inspection
  exhaustion and normal or poisoned inequality refusal. It stays outside the
  public umbrella.
- `AdmissionExamples` has eight whole-function controls: unique/missing/repeated
  matching, distinct source occurrences with equal labels and repeated actions,
  an explicitly unlawful supplied inequality model, and zero-budget refusal
  before a poisoned successor. Additional coverage controls retain both numeric
  rows with equal labels and exclude a step after the first end marker. It stays
  outside the public umbrella.
- `Root` classifies every normal result of the actual initial scan by its
  successful earlier prefix, bounds and callback or comparison answer. No
  equality law is needed for classification. `EqSound` identifies a successful
  selected value literally and establishes `Kripke.Root`. Root lookup retains
  the returned carrier and numeric index; an unknown vertex precedes every
  initial callback. False comparison answers do not imply literal disequality.
- `RootExamples` checks equal labels at distinct numeric vertices, earlier
  missing/error slots, poisoned suffixes, zero/max-request budget boundaries,
  lookup precedence and false-negative equality. It stays outside the public
  umbrella. The controls use supplied generated receivers, without claiming
  successful constructor or native realization for every fixture.
- `RootedWord` composes actual root and word successes on the same admitted
  view. `RootedWordWitness` retains the selected initial prefix and exact action
  path, establishing reachability of the returned endpoint. At that exact
  numeric endpoint, terminality is equivalent to absence of outgoing incidences.
  There is no additional runtime wrapper or dependent sequencing operator.
- `Coverage` gives the converse representation law. Complete admitted rows
  lift every finite `Kripke.enumerated` action path from an exact numeric start
  into an incidence word on the same view. The word retains ordered cached
  actions, actual successor slots, its length and the exact endpoint label.
  Equal labels do not merge numeric occurrences. Every state reachable from
  that represented start is represented; whole-model reachable coverage
  additionally requires `RootsRepresented` for every semantic initial root.
  The input is an action path, without a separately supplied slot word.
- `RootedCoverage` anchors this converse at the actual selected root. Its
  constructor/root theorem retains both returned carriers and the original
  constructor inputs, then covers every finite path from that initial value.
  It assumes neither successful word interpretation nor global root coverage.
  Neither leaf promises that the native interpreter accepts a lifted word:
  capacity and normal accepted comparison answers remain separate premises.
- `CoverageExamples` uses actual constructor/root returns to lift a four-step
  equal-label cycle, identifies the exact one-step lifted word refused at
  capacity zero, and keeps a second initial value outside the presentation.
  It reuses the existing equal-label constructor through its public theorem.
  The imported example leaf also retains the existing first-`End` control.
  It stays outside the public umbrella.
- `Terminal` proves exact outcome equations for the generated `terminal_at`.
  Its finite numeric scan determines whether the requested row has an outgoing
  incidence, without model callbacks, equality laws or a finality-totality premise.
  Unknown indices return None and live rows skip finality. A terminal row retains
  the actual finality acceptance or refusal; its outer failure and divergence
  remain separate. Complete admission gives each normal verdict its enumerated
  semantic meaning at the exact indexed label.
- `RootedTerminal` retains the existing rooted word and the actual classification
  call at its returned path target. Final and NonFinal verdicts establish a
  reachable enumerated terminal with exact policy acceptance or refusal.
  Neither verdict supplies a native completion or deadlock theorem.
- `TerminalExamples` checks lookup and policy precedence, equal-label numeric
  rows, all verdicts and outer effects, and an actual constructor/root/empty-word
  contact. Supplied receiver controls are distinguished from constructor-derived
  admission. It stays outside the public umbrella.
- `Selection` gives a specification composition of the actual root call and
  one supplied word at the returned root's index. Root refusal stops the
  continuation. `WordAttempt` retains the actual root and a nested word result,
  so a normal word refusal keeps its producer. A successful selection packet
  does not imply successful word execution. `WordAttemptWitness` retains both
  actual call equations and literal initial-prefix semantics on either normal
  word result. Only a returned execution receives rooted-path evidence.
  `certify_selected_word` uses the existing Result adapter; proof erasure
  preserves every packet, root refusal, outer failure and divergence.
- `SelectionExamples` checks constructor-derived empty-word success, retained
  initial evidence on normal word refusal, equal-label numeric selection,
  root refusal before a poisoned word, and separate outer effects at either
  stage. It stays outside the public umbrella.
- `AdmittedSelection` composes the actual view constructor with `Selection`.
  `AdmittedWordAttempt` retains that exact view and either normal selection
  result. A root refusal therefore keeps the constructed view, its original
  inputs and its derived `AdmissionWitness`. A normal word refusal also keeps
  the selected root and its initial evidence; only word execution success
  receives rooted-path evidence. Constructor refusal is the enclosing normal
  error and skips selection. Outer failure and divergence construct no packet.
  Constructor admission uses `NeAcceptSound`, separately from true-answer state
  and action equality soundness. The existing certificate adapter erases to
  the whole retaining composition on every channel. This is specification
  sequencing over generated calls, without a new Rust wrapper or source binder.
- `AdmittedSelectionExamples` checks constructor refusal before a poisoned
  continuation, view retention on root refusal, view/root retention on word
  refusal, empty-word execution, outer effects and equal-label numeric roots.
  It stays outside the public umbrella.
- `Path` proves that successful generated admission retains the receiver value,
  source, complete occurrence word, bounded length, and forward incidence path.
- `PathCompletion` proves the converse generated return existence for a bounded
  incidence word at a valid numeric source. Finite suffix induction covers both
  empty words at capacity zero and nonempty paths. The return retains its exact
  carrier, endpoints, length, stored word and `arrow_indices` result.
- `Recheck` proves ordered, positionwise callback evidence and literal agreement
  with cached actions. Selected index and endpoint bounds follow from successful
  reads. Successful true answers of state and action equality must be sound;
  Rust's `Eq` marker alone does not prove those laws.
- `RecheckCompletion` derives an actual generated recheck return from ordered
  `Rechecked` equations and `WordComparisons`. The latter requires normal accepted
  self-comparisons only at the visited target labels and cached actions. Finite
  loop induction proves each vector append fits the slice bound, retaining exact
  action order and repeats. No global callback totality or equality-soundness law
  is needed once those literal equations are supplied.
- `RecheckStops` derives exact generated stopping equations after accepted prefix
  comparisons. A false action comparison returns `ChangedOccurrence` at the
  literal arrow index; outer failure and divergence retain their channels.
  Its outcome mapping requires evidence excluding accepted true. Only the prefix
  and stopping target comparisons must be ready; no suffix comparison is assumed.
  Whole-word interpretation still validates the complete incidence path and its
  capacity before rechecking any occurrence.
- `ExecutionCompletion` composes both returns into actual `interpret_word`
  success and `WordWitness`. Complete admitted rows make every bounded enumerated
  path executable on that same view under `ViewComparisons`, a sufficient
  readiness predicate over its finite targets and cached actions. The actual
  constructor/root wrapper retains their inputs and selects only paths from that
  accepted initial value. It assumes no already-successful word call.
- `ExecutionCompletionExamples` checks actual constructor/root execution of an
  equal-label cycle, zero-capacity empty execution, repeated and reordered
  parallel occurrences, and false or poisoned comparison branches. Supplied
  receiver controls carry no constructor claim. It stays outside the public
  umbrella.
- `Word` composes both actual operations into `WordWitness`. `certify_word`
  attaches that witness without changing the generated computation's normal
  refusals, outer failure, or divergence. `WordOpen` additionally makes each
  selected slot precede the row's first end marker; under that condition the
  owned action list is an enumerated path between the exact endpoint labels.
- `Calibration` obtains legal representative steps from actual constructor and
  interpreter returns on the same view. Each sample retains its numeric source,
  occurrence word, exact singleton returned action and represented endpoint.
  Admission supplies the first-end condition; successful rechecking supplies
  the semantic path. Uniformity across invariant, equal-projection sources and
  invariant closure remain separate premises. Passing reference rows then
  derive the existing singleton selector correctness law and transport every
  admitted model path. Actual interpreter results retain their exact returned
  action word in the reference path.
- `CalibrationExamples` constructs the existing two-occurrence, equal-label
  cycle and obtains an actual singleton interpreter return before building
  sample coverage. The semantic state is Unit; distinct numeric occurrences
  remain separate in the returned carrier. The zero-capacity control cannot
  provide that required singleton return; a uniform model also cannot supply
  passing samples against a wrong reference row. These are generated snapshot
  calibration results, without native effect execution, callback repeat
  stability, reset, availability or liveness claims. The example leaf stays
  outside the public umbrella.
- `CacheUniformity` checks agreement of the actual view's finite cached
  occurrences. Equal projected sources and input keys at invariant sources
  must agree on projected targets and observations. Optional reads reject
  malformed caches and endpoints; repeated occurrences remain distinct.
  The checker needs decidable invariant membership and equality only for
  projected states, input keys and observations. Its exact acceptance law,
  complete admission and literal representation of every invariant source
  derive the existing calibration uniformity premise. The constructor
  corollary binds that evidence to the actual returned view. Source coverage
  and invariant closure remain separate; no callback is rerun by the check.
- `CacheUniformityExamples` distinguishes slot completeness from observation
  uniformity using actual constructor returns. Different raw targets can
  agree under a meaningful projection, while divergent projected targets
  or observations reject the same input key. A passing represented cache
  does not cover unrepresented invariant sources. Additional controls retain
  duplicate occurrences and reject malformed reads. Actual singleton
  interpreter returns reuse the derived uniformity in existing calibration.
  The example leaf stays outside the public umbrella.
- `CalibrationEvidence` constructs the generic indexed calibration package from
  the exact constructor equation, comparison soundness and returned singleton
  samples. Its checked-cache bridge derives uniformity from complete admission,
  literal invariant-source representation and finite cache acceptance. Closure
  remains an independent premise. The resulting package certifies the exact
  enumerated model and maps; it intentionally forgets presentation provenance.
  Equivalent presentations of that same model may share semantic evidence,
  without sharing return equations, numeric words, capacities or native owners.
- `CalibrationEvidenceExamples` constructs packages from actual constructor,
  cache and singleton interpreter returns, then reuses them for supplied local
  and communicating histories. Controls retain meaningful endpoints, distinguish
  legitimate same-model reuse from a mismatched returned receiver, and keep
  product uniformity separate. The example leaf stays outside the public umbrella.
- `RequiredInputs` checks each stored invariant vertex against the finite list
  of required keys for its projected state. A matching cached action must belong
  to that exact numeric source row; a different hidden representative cannot
  supply the input. Optional reads reject unreadable endpoints and misaligned
  caches. The check uses decidable invariant membership and input-key equality,
  without state, action or projected-state equality and without model callbacks.
  Its acceptance law, actual admission and literal invariant-source representation
  derive the generic current-source `RequiredInputs.Reflects` contract. The
  constructor corollary retains the exact returned view. Only the listed keys
  are claimed; completeness of the chosen requirements and reference-offer
  coverage remain caller obligations. Native availability, successful outcomes,
  environmental persistence and lifecycle claims remain separate.
- `RequiredInputsExamples` uses actual constructor returns with state-dependent
  Boolean input keys and distinct observed tags. Controls distinguish missing
  current inputs, wrong numeric rows, unrepresented sources and malformed caches
  from passing finite certificates. The example leaf stays outside the umbrella.
- `RequiredInputSelection` computes the first readable matching occurrence at
  a supplied numeric source and input key. Bounded `Fin` indices convert to the
  existing `Usize` carrier; the scan invokes no model callbacks and extracts no
  data from existence proofs. Selection soundness retains the cache tuple,
  literal row and key, while first-match minimality preserves supplied occurrence
  order. A passing required-input check makes each listed key selectable at a
  represented invariant current row, without global source-coverage premises.
  Complete admission, accepted selected comparisons and singleton capacity
  then produce the actual generated interpreter return for that computed word,
  retaining its exact incidence target and action. Already supplied calibration
  evidence transports that selected step and its invariant; it does not derive
  complete sample coverage from the requirement list. List-backed cache reads
  remain repeated scans, without a constant-time or linear-runtime claim.
  Selection alone does not admit the whole cache, control native scheduling or
  establish a domain refusal when it returns `none`.
- `RequiredInputSelectionExamples` connects actual construction and checking to
  computed occurrence words and calibrated interpreter returns. Controls retain
  blocked aliases, wrong numeric rows, unreadable receivers, duplicate occurrence
  order and empty demands. Insufficient capacity and false, failed or divergent
  comparisons distinguish a readable cache match from generated interpretation.
  Raw malformed or duplicate receivers carry no admission claim. The example
  leaf stays outside the public umbrella.
- `RequiredJointSelection` refines the existing unary keys to compute the first
  readable compatible pair at two supplied numeric rows. Original local keys,
  exact communication result and requested joint key remain visible. Soundness,
  local absence, completeness and lexicographic minimality preserve occurrence
  identity and order; independent first matches need not communicate. Separate
  admissions, accepted comparisons and singleton capacities establish both
  actual generated interpreter returns and their incidence endpoints. Existing
  component calibration evidence then transports the declared joint product
  step and paired invariant, without requiring product uniformity. Selection
  establishes neither native rendezvous nor global input absence, persistence or
  a desired outcome. Repeated scans and supplied communication have no CPU-cost
  guarantee.
- `RequiredJointSelectionExamples` computes a later compatible pair when the
  independent first occurrences do not communicate, then retains both actual
  generated returns and the calibrated joint step. Controls distinguish absent
  communication and wrong joint keys, blocked equal-label numeric aliases,
  unreadable raw candidates, duplicate order, either-side zero capacity, and
  false, failed or divergent selected comparisons. Raw malformed or duplicate
  receivers carry no admission claim. The leaf stays outside the umbrella.
- `RequiredJointInputs` checks finite product demands at every stored invariant
  numeric row pair. Each demand retains its original left, right and joint keys;
  a readable compatible occurrence pair must exist at those exact rows. The
  check reuses the computed selector and invokes no model callbacks. It checks
  demanded availability, so unrelated malformed occurrences may remain outside
  its claim. Exact constructor returns provide complete admission separately.
  Current source reads, invariant membership and a listed demand then select
  both words; capacity and accepted comparisons produce their actual generated
  returns. Existing component evidence calibrates the declared joint step and
  closes the paired invariant. Empty or repeated demands establish no policy
  completeness or resource multiplicity. Native availability, atomicity,
  persistent authority, lifecycle and CPU-cost guarantees remain separate.
- `RequiredJointInputsExamples` connects an actual checked demand policy to a
  later compatible pair and both calibrated generated returns. Controls retain
  original operand keys, distinguish local availability from joint availability,
  reject equal-label numeric aliases, and separate demanded checking from whole
  presentation admission. Empty and duplicate demands, invariant exclusions,
  zero capacities and comparison effects retain their precise scope. The leaf
  stays outside the umbrella.
- `RequiredJointWords` computes paired occurrence words over evolving literal
  row indices. At each row pair it follows the first listed joint demand through
  the existing compatible-pair selector. Both current labels are read before
  stopping at zero fuel or an empty policy. Its ordered proof trace retains
  original operand keys, exact communication, selected occurrences and incidence
  chaining. Soundness and equal fuel-bounded lengths need no admission premise.
  The converse trace law reconstructs the exact producer return without admission.
  Checked availability, separate admissions and explicit component invariant
  closure establish computation success. The exact computed words then use the
  existing full-word interpreter completion law and component calibration.
  Empty policy supplies no terminality; finite fuel supplies no fairness or
  lifecycle claim. This producer governs immutable certificate data and imposes
  no native scheduling or atomicity contract.
- `RequiredJointWordsExamples` exercises changing-state generated returns and
  their ordered joint reference observations. Admitted equal-label aliases keep
  numeric endpoint identity. Zero fuel, live empty policy and cycles distinguish
  bounded production from successful termination. Whole-word capacity and late
  comparison refusal, failure or divergence retain the generated outcomes;
  component returns alone cannot repair incompatible reference communication.
  The leaf stays outside the umbrella.
- `RequiredJointWordStops` reconstructs the shorter producer run with both words
  and the joint word equal to their exact prefixes. Its `CalibratedPrefix`
  proposition retains initial label reads, numeric midpoints, actual standalone
  prefix returns, word witnesses, concrete and reference joint paths, and the
  paired invariant. Symmetric stopping bridges preserve the full call's exact
  false, failure or divergence outcome alongside that proposition. They require
  full capacity only on the stopped side, prefix capacity on the other side,
  and the existing original-map calibration and communication premises.
  A failed full call returns no prefix execution packet. These separate calls
  establish no native joint commit, rollback or reference refusal event.
- `RequiredJointWordStopsExamples` uses admitted generated views to distinguish
  a late alias's arrow index from its word position. False, failure and divergence
  share the same calibrated prefix; zero-prefix stops and both stopping sides
  retain exact outcomes. Capacity refusal precedes a poisoned comparison, and
  one component's full success can coexist with the other's stop while the
  planned reference path remains legal. The leaf stays outside the umbrella.
- `Synchronization` binds two independent constructor and returned-sample
  boundaries to the existing communicating product of their exact enumerated
  snapshots. Models, state and error types, capacities, comparisons and input
  maps may differ; the action alphabet and observation map are shared. Each
  component's actual samples construct its indexed calibration package.
  Communication compatibility and both invariant-closure premises then certify the paired
  selector, every supplied product path and the existing recorded-execution
  fold, retaining the mapped word and both projected endpoints.
- `SynchronizationExamples` derives both constructor returns and actual
  singleton words before recording independent and joint product steps.
  The joint label differs from each component's local action. Passing
  component samples cannot repair a wrong reference communication result,
  and the joint singleton cannot return from either local interpreter at
  the chosen source, at any capacity.
  Semantic Unit endpoints are trivial; numeric occurrences remain distinct.
  The product recording is a mathematical composition of snapshot evidence;
  a generated product executor, native sharing, initial-root coverage,
  availability, hiding and liveness require separate correspondence.
  The example leaf stays outside the public umbrella.
- `Examples` checks concrete identities, parallel occurrences, repeated cycles,
  and admission refusals. It is built through `Minerva.Verification.*` and stays
  outside the public umbrella.
- `CarrierIdentity` separates a partial live-owner world from reference validity,
  targeting and the thin-pointer primitive contract. Its two-way guard law derives
  alias acceptance and foreign refusal from targeting and live-owner separation.
  Name changes and extensions preserve targets. Non-factorization rules out an
  exact deterministic membership primitive over erased payloads alone.
- `CarrierGuard` specifies the blocked native wrapper with a supplied Boolean
  guard and the actual generated path-read/recheck core. Foreign refusal precedes
  both operations. Successful results retain the supplied path and ordered
  callback actions; an owner-indexed payload snapshot connects carrier values.
- `IdentityExamples` checks distinct borrow events, foreign equal payloads,
  projected fields, framing, name changes, scoped validity, foreign precedence
  over poisoned prefix reads/callback failure, and retained accepted-core
  failure/divergence. These are supplied model instances, not native-memory or
  translator proofs. It stays outside the public umbrella.

The canonical extraction selects the generic constructor, root, word and indexed
terminal entries directly.
Constructor success proves forward cache soundness, unique numeric occurrences,
first ends and complete enabled-step coverage for every supplied numeric row.
Complete rows establish representation of every enumerated state reachable
from a represented start. This does not establish coverage of other components
or equality with a caller's intended relation. Root admission proves initiality
of its selected successful value, not exhaustive initial enumeration or success
of every semantic root. A forged Lean `ClosedView` value carries no automatic
admission witness. Deadlock, fairness, temporal completion and native custody
remain separate obligations. Terminality alone does not distinguish successful completion from
deadlock. Rechecking one selected slot alone does not establish `WordOpen`;
successful constructor admission now supplies that evidence separately.
Converse coverage uses the same first-`End` semantics. A successful `.Step`
callback after that end is outside `Kripke.enumerated`. Logical finite words
have no fixed capacity; generated `interpret_word` retains its checked capacity
and may refuse a represented word. The completion leaves establish actual
generated return existence when capacity and normal accepted comparison
premises hold. One-way equality soundness alone permits false-negative, failed
or divergent comparisons. These theorems use the pure provider vector model;
they establish neither native allocation success nor mutable callback stability.

The functional carrier equation concerns one receiver value. Rust borrowing and
the exact-address guard of the separate arbitrary-path entry remain source
contracts. Neither address identity nor native allocation is proved by these
equations. The conditional identity layer proves what follows from supplied
validity, targeting, separation and primitive contracts. Establishing those
contracts from Rust memory semantics, connecting native path/view values to the
generated snapshots, and proving native control flow, guard purity and callback
correspondence remain open. `interpret_with_guard` is a specification, not a
new generated wrapper or a replacement for `interpret_word`. It does not model
callback traces or mutable poststates and grants no rollback guarantee. A later
effectful bridge must relate actual returned state, including ordinary refusals.
Logical owner names grant no dereference authority or persistent address identity.
The native `terminal` method keeps its exact-address guard before classification.
`terminal_at` instead constructs the vertex on its own view; None is its checked
lookup outcome. Both use the same classification core. Isolating the finite scan
from the borrowed vertex avoids the pinned translator's loop-join limitation;
this does not establish the separate native guard contract.
The reached external operations use shared executable `OptionModel.ok_or` and
`ArrayIntoIterModel` definitions. Root lookup reuses the single `then_some`
definition in `BoolModel`, moved unchanged from Span. Native evaluation and iterator/destructor conformance remain
outside the model. Exact theorem guards exclude uninterpreted extraction axioms
and `sorryAx`.

`module-guard-counts.tsv` enrolls every leaf in the proof hygiene gate.
The enclosing Kripke inventory records only this boundary's aggregate import.

Run from `proofs`:

```sh
lake build Minerva.Verification.KripkeQuiver Minerva.Verification.KripkeQuiver.Examples Minerva.Verification.KripkeQuiver.IdentityExamples Minerva.Verification.KripkeQuiver.CollectionExamples Minerva.Verification.KripkeQuiver.AdmissionExamples Minerva.Verification.KripkeQuiver.RootExamples Minerva.Verification.KripkeQuiver.SelectionExamples Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples Minerva.Verification.KripkeQuiver.TerminalExamples
lake build Minerva.Verification.KripkeQuiver.Coverage Minerva.Verification.KripkeQuiver.RootedCoverage Minerva.Verification.KripkeQuiver.CoverageExamples
lake build Minerva.Verification.KripkeQuiver.PathCompletion Minerva.Verification.KripkeQuiver.RecheckCompletion Minerva.Verification.KripkeQuiver.ExecutionCompletion Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples
lake build Minerva.Verification.KripkeQuiver.CacheUniformity Minerva.Verification.KripkeQuiver.CacheUniformityExamples
lake build Minerva.Verification.KripkeQuiver.CalibrationEvidence Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples
lake build Minerva.Verification.KripkeQuiver.RequiredInputs Minerva.Verification.KripkeQuiver.RequiredInputsExamples
lake build Minerva.Verification.KripkeQuiver.RequiredInputSelection Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples
lake build Minerva.Verification.KripkeQuiver.RequiredJointSelection Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples
lake build Minerva.Verification.KripkeQuiver.RequiredJointInputs Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples
lake build Minerva.Verification.KripkeQuiver.RequiredJointWords Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples
lake build Minerva.Verification.KripkeQuiver.RecheckStops Minerva.Verification.KripkeQuiver.RequiredJointWordStops Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples
./verify-lean.sh --check-imports-only
```
