import Minerva.Experiments.TypedContinuation

set_option autoImplicit false

/-!
# Normalization controls for exact typed continuation replay

One two-call admission isolates three differences between normalization policies. The
first call returns a domain refusal with the word required by the retry. Administrative
branches can change the available retry outcome, leave two compatible normal forms,
or reach one normal form with different live handle correspondences.
-/

namespace Minerva.Experiments.ContinuationNormalizationControls

open MinervaOrder.Spine (LTS)
open Minerva.Transition (RecordedEdges)
open Minerva.Experiments.TypedContinuation

abbrev Word := Fin 10

inductive Protocol
  | update
  | retry (word : Word)
  deriving DecidableEq

inductive Request : Protocol → Type
  | update : Request .update
  | retry (word : Word) : Request (.retry word)
  deriving DecidableEq

inductive Reply : {p : Protocol} → Request p → Type
  | refused (word : Word) : Reply .update
  | finished {word : Word} (checkpoint : Word) : Reply (.retry word)
  | outerFailure {word : Word} : Reply (.retry word)
  deriving DecidableEq

inductive Occurrence
  | update | retry
  deriving DecidableEq

inductive Observation
  | entry | waiting | complete

inductive Cut
  | entry | pending | primary | alternate | primaryDone | alternateDone | faulted
  deriving DecidableEq

inductive Scenario
  | failing | compatible | rebinds

inductive Handle
  | primary | spare
  deriving DecidableEq

inductive Transport
  | keep | rebind
  deriving DecidableEq

def observe : Cut → Observation
  | .entry => .entry
  | .pending | .primary | .alternate => .waiting
  | .primaryDone | .alternateDone | .faulted => .complete

inductive Admin : Scenario → Cut → Unit → Cut → Prop
  | primary (scenario : Scenario) : Admin scenario .pending () .primary
  | failing : Admin .failing .pending () .alternate
  | compatible : Admin .compatible .pending () .alternate

def silent (scenario : Scenario) : LTS Cut Unit := ⟨Admin scenario⟩

def rank : Cut → Nat
  | .pending => 1
  | _ => 0

theorem admin_observation {scenario : Scenario} {start reached : Cut} {label : Unit}
    (step : (silent scenario).step start label reached) : observe reached = observe start := by
  cases step <;> rfl

private theorem record_observation {scenario : Scenario} {cut : Cut}
    {edges : RecordedEdges Cut Unit} (valid : RecordedEdges.Valid (silent scenario) cut edges) :
    ∀ entry ∈ edges, observe entry.2 = observe cut := by
  induction edges generalizing cut with
  | nil =>
    intro _ member
    cases member
  | cons head _ ih =>
    intro entry member
    cases member with
    | head => exact admin_observation valid.1
    | tail _ later => exact (ih valid.2 entry later).trans (admin_observation valid.1)

theorem admin_rank {scenario : Scenario} {start reached : Cut} {label : Unit}
    (step : (silent scenario).step start label reached) : rank reached < rank start := by
  cases step <;> exact Nat.zero_lt_succ 0

private theorem terminal_of_ne_pending {scenario : Scenario} {cut : Cut}
    (notPending : cut ≠ .pending) : (silent scenario).Terminal cut := by
  intro _ _ step
  cases step <;> exact notPending rfl

private theorem empty_from_terminal {scenario : Scenario} {cut : Cut}
    (terminal : (silent scenario).Terminal cut) {edges : RecordedEdges Cut Unit}
    (valid : RecordedEdges.Valid (silent scenario) cut edges) : edges = [] := by
  cases edges with
  | nil => rfl
  | cons head _ => exact False.elim (terminal head.1 head.2 valid.1)

def primaryRecord : RecordedEdges Cut Unit := [((), .primary)]
def alternateRecord : RecordedEdges Cut Unit := [((), .alternate)]

private theorem valid_records {scenario : Scenario} {cut : Cut}
    {edges : RecordedEdges Cut Unit} (valid : RecordedEdges.Valid (silent scenario) cut edges) :
    edges = [] ∨ cut = .pending ∧ (edges = primaryRecord ∨
      (scenario = .failing ∨ scenario = .compatible) ∧ edges = alternateRecord) := by
  cases edges with
  | nil => exact Or.inl rfl
  | cons head rest =>
    obtain ⟨label, reached⟩ := head
    obtain ⟨step, tail⟩ := valid
    cases step <;> rw [empty_from_terminal (terminal_of_ne_pending (by decide)) tail]
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨Or.inl rfl, rfl⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨Or.inr rfl, rfl⟩⟩

def next {p : Protocol} {request : Request p} : Reply request → Option Protocol
  | .refused word => some (.retry word)
  | .finished _ | .outerFailure => none

def signature : Signature where
  Protocol := Protocol
  Req := Request
  Ret := Reply
  next := fun _ reply => next reply
  Obs := Observation
  Occurrence := Occurrence

def refusal : Call signature .update := ⟨.update, .update, .refused 9⟩
def success : Call signature (.retry 9) := ⟨.retry, .retry 9, .finished 7⟩
def failure : Call signature (.retry 9) := ⟨.retry, .retry 9, .outerFailure⟩

inductive Admission : {p : Protocol} → Observation → Call signature p → Observation → Prop
  | update : Admission .entry refusal .waiting
  | retry : Admission .waiting success .complete

inductive Step : Scenario → {p : Protocol} → Cut → Call signature p → Cut → Prop
  | update (scenario : Scenario) : Step scenario .entry refusal .pending
  | primary (scenario : Scenario) : Step scenario .primary success .primaryDone
  | alternate : Step .compatible .alternate success .alternateDone
  | primaryFault (scenario : Scenario) : Step scenario .primary failure .faulted
  | alternateFault : Step .failing .alternate failure .faulted

private theorem update_reached {scenario : Scenario} {cut : Cut}
    (step : Step scenario .entry refusal cut) : cut = .pending := by
  cases step
  rfl

abbrev Binding := Option Handle

def live : Binding := some .primary
def spare : Binding := some .spare

inductive Travels : Scenario → Cut → Binding → RecordedEdges Cut Unit →
    Transport → Binding → Prop
  | stay (scenario : Scenario) (cut : Cut) (binding : Binding) :
      Travels scenario cut binding [] .keep binding
  | primary (scenario : Scenario) : Travels scenario .pending live primaryRecord .keep live
  | alternate (scenario : Scenario) (allowed : scenario = .failing ∨ scenario = .compatible) :
      Travels scenario .pending live alternateRecord .keep live
  | rebind : Travels .rebinds .pending live primaryRecord .rebind spare

def checkedTransport (before : Binding) (transport : Transport) (after : Binding) : Prop :=
  match transport with
  | .keep => after = before
  | .rebind => before = live ∧ after = spare

def protocolAt : Cut → Option Protocol
  | .entry => some .update
  | .pending | .primary | .alternate => some (.retry 9)
  | .primaryDone | .alternateDone | .faulted => none

def bindingAt (scenario : Scenario) (cut : Cut) (binding : Binding) : Prop :=
  match cut with
  | .entry | .pending => binding = live
  | .primary => binding = live ∨ scenario = .rebinds ∧ binding = spare
  | .alternate => binding = live ∧ (scenario = .failing ∨ scenario = .compatible)
  | .primaryDone | .alternateDone | .faulted => binding = none

def returnedBinding : Protocol → Binding
  | .update => live
  | .retry _ => none

def model (scenario : Scenario) : Model signature where
  Cut := Cut
  Binding := Binding
  Admin := Unit
  Transport := Transport
  silent := silent scenario
  transports := Travels scenario
  checkedTransport := fun _ _ before _ transport after => checkedTransport before transport after
  observe := observe
  invariant := fun node cut binding => node.1 = protocolAt cut ∧ bindingAt scenario cut binding
  admit := Admission
  visible := Step scenario
  ownership := fun {p} _ before _ _ after => before = live ∧ after = returnedBinding p

def updateEdge (scenario : Scenario) : Edge (model scenario) .update .entry :=
  ⟨refusal, .waiting, .update⟩

def retryEdge (scenario : Scenario) : Edge (model scenario) (.retry 9) .waiting :=
  ⟨success, .complete, .retry⟩

def refusalRetry (scenario : Scenario) :
    Path (model scenario) (some .update, .entry) (none, .complete) :=
  .cons (updateEdge scenario) (.cons (retryEdge scenario) (.nil _))

private theorem transport_exists {scenario : Scenario} {node : Node signature} {cut : Cut}
    {binding : Binding} (bound : Related (model scenario) node cut binding)
    {edges : RecordedEdges Cut Unit} (valid : RecordedEdges.Valid (silent scenario) cut edges) :
    ∃ transport carried, Travels scenario cut binding edges transport carried := by
  rcases valid_records valid with rfl | ⟨rfl, branch⟩
  · exact ⟨.keep, binding, .stay scenario cut binding⟩
  · have owned : binding = live := bound.2.2
    subst binding
    rcases branch with rfl | ⟨allowed, rfl⟩
    · exact ⟨.keep, live, .primary scenario⟩
    · exact ⟨.keep, live, .alternate scenario allowed⟩

private theorem transport_sound {scenario : Scenario} {node : Node signature} {cut : Cut}
    {binding : Binding} (bound : Related (model scenario) node cut binding)
    (seg : Segment (model scenario) cut binding) :
    checkedTransport binding seg.transport seg.binding ∧
      Related (model scenario) node seg.finish seg.binding := by
  obtain ⟨edges, _, transport, carried, moved⟩ := seg
  change Travels scenario cut binding edges transport carried at moved
  cases moved with
  | stay => exact ⟨rfl, bound⟩
  | primary => exact ⟨rfl, bound.1, bound.2.1, Or.inl rfl⟩
  | alternate _ allowed => exact ⟨rfl, bound.1, bound.2.1, rfl, allowed⟩
  | rebind => exact ⟨⟨rfl, rfl⟩, bound.1, bound.2.1, Or.inr ⟨rfl, rfl⟩⟩

def scheduled : Cut → RecordedEdges Cut Unit
  | .pending => primaryRecord
  | _ => []

private theorem scheduled_valid (scenario : Scenario) (cut : Cut) :
    RecordedEdges.Valid (silent scenario) cut (scheduled cut) := by
  cases cut <;> first | exact ⟨Admin.primary scenario, True.intro⟩ | exact True.intro

private theorem scheduled_normal (scenario : Scenario) (cut : Cut) :
    (silent scenario).Terminal (RecordedEdges.finish cut (scheduled cut)) := by
  cases cut <;> exact terminal_of_ne_pending (fun impossible => by cases impossible)

def pinned (scenario : Scenario) : Mode (model scenario) where
  permits := fun _ cut _ edges => edges = scheduled cut
  covers := fun bound _ valid _ => transport_exists bound valid
  sound := fun bound seg _ => transport_sound bound seg
  preserves := fun bound _ valid _ entry member => (record_observation valid entry member).trans bound.1

/-- Every valid recording ending in a normal form is admitted, independently of the retry. -/
def universal (scenario : Scenario) : Mode (model scenario) where
  permits := fun _ cut _ edges => (silent scenario).Terminal (RecordedEdges.finish cut edges)
  covers := fun bound _ valid _ => transport_exists bound valid
  sound := fun bound seg _ => transport_sound bound seg
  preserves := fun bound _ valid _ entry member => (record_observation valid entry member).trans bound.1

private def stayPackage {scenario : Scenario} {mode : Mode (model scenario)}
    {node : Node signature} {cut : Cut} {binding : Binding}
    (allowed : mode.permits node cut binding []) : Package mode node cut binding :=
  ⟨⟨[], True.intro, .keep, binding, .stay scenario cut binding⟩, allowed⟩

private def primaryPackage {scenario : Scenario} {mode : Mode (model scenario)}
    {node : Node signature} (allowed : mode.permits node .pending live primaryRecord) :
    Package mode node .pending live :=
  ⟨⟨primaryRecord, ⟨.primary scenario, True.intro⟩, .keep, live, .primary scenario⟩, allowed⟩

private def updateReceipt {scenario : Scenario} {mode : Mode (model scenario)}
    {cut : Cut} {binding : Binding} {n : Package mode (some .update, .entry) cut binding}
    (reached : n.finish = .entry) (owned : n.binding = live) : Receipt (updateEdge scenario) n :=
  ⟨refusal, .pending, live, reached.symm ▸ Step.update scenario, rfl, ⟨owned, rfl⟩, rfl, rfl, rfl⟩

private def retryReceipt {scenario : Scenario} {mode : Mode (model scenario)}
    {cut target : Cut} {binding : Binding} {n : Package mode (some (.retry 9), .waiting) cut binding}
    (step : Step scenario n.finish success target) (owned : n.binding = live)
    (observed : observe target = .complete) (terminal : protocolAt target = none)
    (released : bindingAt scenario target none) : Receipt (retryEdge scenario) n :=
  ⟨success, target, none, step, rfl, ⟨owned, rfl⟩, observed, terminal.symm, released⟩

theorem pinned_refusal_retry :
    Lift (pinned .failing) (refusalRetry .failing) .entry live := by
  have entryBound : Related (model .failing) (some .update, .entry) .entry live := ⟨rfl, rfl, rfl⟩
  refine ⟨entryBound, ⟨stayPackage rfl⟩, fun first => ?_⟩
  have firstCut : first.finish = .entry := congrArg (RecordedEdges.finish .entry) first.allowed
  have firstBound := (first.checked entryBound).2
  rw [firstCut] at firstBound
  let returned := updateReceipt (n := first) firstCut firstBound.2.2
  refine ⟨returned, returned.related, ⟨primaryPackage rfl⟩, fun retry => ?_⟩
  have retryCut : retry.finish = .primary := congrArg (RecordedEdges.finish .pending) retry.allowed
  have retryBound := (retry.checked returned.related).2
  rw [retryCut] at retryBound
  have owned : retry.binding = live := retryBound.2.2.resolve_right (fun h => by cases h.1)
  let finished := retryReceipt (n := retry) (target := .primaryDone)
    (retryCut.symm ▸ Step.primary .failing) owned rfl rfl rfl
  exact ⟨finished, finished.related⟩

def failingPackage : Package (universal .failing) (some (.retry 9), .waiting) .pending live :=
  ⟨⟨alternateRecord, ⟨.failing, True.intro⟩, .keep, live, .alternate .failing (Or.inl rfl)⟩,
    terminal_of_ne_pending (by decide)⟩

theorem alternate_fault_consumes_owner :
    Step .failing failingPackage.finish failure .faulted ∧
      (model .failing).ownership failingPackage.finish failingPackage.binding failure .faulted none ∧
      observe failingPackage.finish = observe .pending ∧ observe .faulted = .complete :=
  ⟨.alternateFault, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem failing_package_no_match : ¬ Nonempty (Receipt (retryEdge .failing) failingPackage) := by
  rintro ⟨receipt⟩
  have step : Step .failing .alternate receipt.actual receipt.reached := receipt.stepped
  have exactCall : receipt.actual = success := receipt.exactCall
  rw [exactCall] at step
  cases step

theorem failing_universal_back : ¬ Back (universal .failing) := by
  intro back
  exact failing_package_no_match
    ((back (s := .pending) (b := live) ⟨rfl, rfl, rfl⟩ (retryEdge .failing)).2 failingPackage)

theorem failing_universal_refusal_retry :
    ¬ Lift (universal .failing) (refusalRetry .failing) .entry live := by
  intro lifted
  obtain ⟨first, tail⟩ := lifted.2.2 (stayPackage (terminal_of_ne_pending (by decide)))
  have step : Step .failing .entry first.actual first.reached := first.stepped
  have exactCall : first.actual = refusal := first.exactCall
  rw [exactCall] at step
  rw [update_reached step, first.ownership.2] at tail
  obtain ⟨retry, _⟩ := tail.2.2 failingPackage
  exact failing_package_no_match ⟨retry⟩

private theorem entry_cut {scenario : Scenario} {cut : Cut} {binding : Binding}
    (bound : Related (model scenario) (some .update, .entry) cut binding) :
    cut = .entry ∧ binding = live := by
  cases cut
  case entry => exact ⟨rfl, bound.2.2⟩
  all_goals exact nomatch bound.1

private theorem compatible_retry_cut {cut : Cut} {binding : Binding}
    (bound : Related (model .compatible) (some (.retry 9), .waiting) cut binding)
    (normal : (silent .compatible).Terminal cut) :
    (cut = .primary ∨ cut = .alternate) ∧ binding = live := by
  cases cut
  case pending => exact False.elim (normal () .primary (.primary .compatible))
  case primary => exact ⟨Or.inl rfl, bound.2.2.resolve_right (fun h => by cases h.1)⟩
  case alternate => exact ⟨Or.inr rfl, bound.2.2.1⟩
  all_goals exact nomatch bound.1

private def scheduledNormalizer (scenario : Scenario) : Normalizer (universal scenario) := by
  intro _ _ cut binding bound _
  refine ⟨⟨scheduled cut, scheduled_valid scenario cut, .keep, binding, ?_⟩,
    scheduled_normal scenario cut⟩
  cases cut
  case pending =>
    have owned : binding = live := bound.2.2
    subst binding
    exact .primary scenario
  all_goals exact Travels.stay scenario _ binding

private def returnedCut : Cut → Cut
  | .entry => .pending
  | .primary => .primaryDone
  | .alternate => .alternateDone
  | cut => cut

private theorem compatible_completion {p : Protocol} {o : Observation} {cut : Cut}
    {binding : Binding} (edge : Edge (model .compatible) p o)
    (bound : Related (model .compatible) (some p, o) cut binding)
    (normal : (silent .compatible).Terminal cut) :
    Step .compatible cut edge.call (returnedCut cut) ∧
      (model .compatible).ownership cut binding edge.call (returnedCut cut) (returnedBinding p) ∧
      observe (returnedCut cut) = edge.observation ∧
      (model .compatible).invariant (edge.call.target (observe (returnedCut cut)))
        (returnedCut cut) (returnedBinding p) := by
  obtain ⟨_, _, admitted⟩ := edge
  cases admitted with
  | update =>
    obtain ⟨rfl, rfl⟩ := entry_cut bound
    exact ⟨.update .compatible, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  | retry =>
    obtain ⟨rfl | rfl, rfl⟩ := compatible_retry_cut bound normal
    · exact ⟨.primary .compatible, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact ⟨.alternate, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

private def compatibleSelector : Selector (universal .compatible) := by
  intro p _ _ _ bound edge n
  have completion := compatible_completion edge (n.checked bound).2 n.allowed
  exact ⟨edge.call, returnedCut n.finish, returnedBinding p, completion.1, rfl,
    completion.2.1, completion.2.2.1, completion.2.2.2⟩

theorem compatible_universal_back : Back (universal .compatible) :=
  back_of_selector (scheduledNormalizer .compatible) compatibleSelector

theorem compatible_universal_refusal_retry :
    Lift (universal .compatible) (refusalRetry .compatible) .entry live :=
  (back_iff_everyPath.mp compatible_universal_back)
    (show Related (model .compatible) (some .update, .entry) .entry live from ⟨rfl, rfl, rfl⟩)
    (refusalRetry .compatible)

private theorem terminal_reach_eq {scenario : Scenario} {cut target : Cut}
    (normal : (silent scenario).Terminal cut) (reached : (silent scenario).Reach cut target) :
    cut = target := by
  obtain ⟨word, path⟩ := (LTS.reach_iff_path _).mp reached
  cases path with
  | nil => rfl
  | cons step _ => exact False.elim (normal _ _ step)

theorem compatible_endpoints_unjoinable :
    (silent .compatible).Reach .pending .primary ∧ (silent .compatible).Reach .pending .alternate ∧
      ¬ ∃ common, (silent .compatible).Reach .primary common ∧
        (silent .compatible).Reach .alternate common := by
  refine ⟨LTS.Reach.single (.primary .compatible), LTS.Reach.single .compatible, ?_⟩
  rintro ⟨common, left, right⟩
  have primaryEq := terminal_reach_eq (terminal_of_ne_pending (by decide)) left
  have alternateEq := terminal_reach_eq (terminal_of_ne_pending (by decide)) right
  cases primaryEq.trans alternateEq.symm

def keepPackage : Package (universal .rebinds) (some (.retry 9), .waiting) .pending live :=
  primaryPackage (terminal_of_ne_pending (by decide))

def rebindPackage : Package (universal .rebinds) (some (.retry 9), .waiting) .pending live :=
  ⟨⟨primaryRecord, ⟨.primary .rebinds, True.intro⟩, .rebind, spare, .rebind⟩,
    terminal_of_ne_pending (by decide)⟩

/-- For each permitted record, an endpoint test can exhibit a transport that works. -/
theorem rebind_endpoint_coverage {edges : RecordedEdges Cut Unit}
    (valid : RecordedEdges.Valid (silent .rebinds) .pending edges)
    (normal : (silent .rebinds).Terminal (RecordedEdges.finish .pending edges)) :
    ∃ n : Package (universal .rebinds) (some (.retry 9), .waiting) .pending live,
      n.edges = edges ∧ n.finish = .primary ∧ Nonempty (Receipt (retryEdge .rebinds) n) := by
  rcases valid_records valid with rfl | ⟨_, rfl | ⟨scenario, _⟩⟩
  · exact False.elim (normal () .primary (.primary .rebinds))
  · exact ⟨keepPackage, rfl, rfl,
      ⟨retryReceipt (n := keepPackage) (.primary .rebinds) rfl rfl rfl rfl⟩⟩
  · rcases scenario with h | h <;> cases h

theorem rebind_only_ownership_fails :
    Step .rebinds rebindPackage.finish success .primaryDone ∧
      success = (retryEdge .rebinds).call ∧
      observe .primaryDone = (retryEdge .rebinds).observation ∧
      (model .rebinds).invariant (success.target (observe .primaryDone)) .primaryDone none ∧
      ∀ binding, ¬ (model .rebinds).ownership rebindPackage.finish rebindPackage.binding
        success .primaryDone binding :=
  ⟨.primary .rebinds, rfl, rfl, ⟨rfl, rfl⟩, fun _ owned => by cases owned.1⟩

theorem same_endpoint_distinct_transport :
    keepPackage.edges = rebindPackage.edges ∧ keepPackage.finish = rebindPackage.finish ∧
      keepPackage.transport ≠ rebindPackage.transport ∧
      Nonempty (Receipt (retryEdge .rebinds) keepPackage) ∧
      ¬ Nonempty (Receipt (retryEdge .rebinds) rebindPackage) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro same
    cases same
  · exact ⟨retryReceipt (n := keepPackage) (.primary .rebinds) rfl rfl rfl rfl⟩
  · rintro ⟨receipt⟩
    have owned : spare = live := receipt.ownership.1
    cases owned

theorem rebind_universal_back_fails : ¬ Back (universal .rebinds) := by
  intro back
  obtain ⟨_, _, _, _, noMatch⟩ := same_endpoint_distinct_transport
  have bound : Related (model .rebinds) (some (.retry 9), .waiting) .pending live := ⟨rfl, rfl, rfl⟩
  exact noMatch ((back bound (retryEdge .rebinds)).2 rebindPackage)

private def isFinished {p : Protocol} {request : Request p} : Reply request → Bool
  | .finished _ => true
  | _ => false

theorem executor_may_return_other_outcome :
    ∃ n : Package (pinned .failing) (some (.retry 9), .waiting) .pending live,
      Nonempty (Receipt (retryEdge .failing) n) ∧ Step .failing n.finish failure .faulted ∧
      failure.request = success.request ∧ failure.occurrence = success.occurrence ∧ failure ≠ success := by
  let n : Package (pinned .failing) (some (.retry 9), .waiting) .pending live := primaryPackage rfl
  refine ⟨n, ⟨retryReceipt (n := n) (.primary .failing) rfl rfl rfl rfl⟩, .primaryFault .failing,
    rfl, rfl, fun same => ?_⟩
  have impossible : false = true := congrArg
    (fun call : Call signature (.retry 9) => @isFinished (.retry 9) call.request call.returned) same
  cases impossible

private def checkEntry : Node signature → Cut → Binding → Bool
  | (some .update, .entry), .entry, some .primary => true
  | _, _, _ => false

private def refusalRow : Row (model .compatible) :=
  ⟨[], .keep, live, ⟨.update, refusal⟩, .pending, live⟩

private def retryRow : Row (model .compatible) :=
  ⟨primaryRecord, .keep, live, ⟨.retry 9, success⟩, .primaryDone, none⟩

/-- Keep the dependent request and reply together when deciding row equality. -/
private abbrev CallFields := (p : Protocol) × Occurrence × ((request : Request p) × Reply request)

private structure RowFields where
  edges : RecordedEdges Cut Unit
  transport : Transport
  normalizedBinding : Binding
  call : CallFields
  reached : Cut
  binding : Binding
  deriving DecidableEq

private def rowFields (row : Row (model .compatible)) : RowFields :=
  ⟨row.edges, row.transport, row.normalizedBinding,
    ⟨row.call.1, row.call.2.occurrence, ⟨row.call.2.request, row.call.2.returned⟩⟩,
    row.reached, row.binding⟩

private def rowOfFields : RowFields → Row (model .compatible)
  | ⟨edges, transport, normalized, ⟨p, occurrence, ⟨request, reply⟩⟩, reached, binding⟩ =>
    ⟨edges, transport, normalized, ⟨p, ⟨occurrence, request, reply⟩⟩, reached, binding⟩

private instance : DecidableEq (Row (model .compatible)) := fun left right =>
  match decEq (rowFields left) (rowFields right) with
  | .isTrue same => .isTrue (congrArg rowOfFields same)
  | .isFalse different => .isFalse (fun same => different (congrArg rowFields same))

/-- Recognize the full rows at the two boundaries of the selected execution. -/
private def checkRow (cut : Cut) (binding : Binding) (row : Row (model .compatible)) : Bool :=
  match cut, binding with
  | .entry, some .primary => decide (row = refusalRow)
  | .pending, some .primary => decide (row = retryRow)
  | _, _ => false

private theorem checkRow_sound {p : Protocol} {o : Observation} {cut : Cut} {binding : Binding}
    {edge : Edge (model .compatible) p o} {row : Row (model .compatible)}
    (bound : Related (model .compatible) (some p, o) cut binding)
    (checked : checkRow cut binding row = true) :
    ∃ (n : Package (universal .compatible) (some p, o) cut binding) (r : Receipt edge n),
      r.row = row := by
  unfold checkRow at checked
  split at checked
  next =>
    have same : row = refusalRow := of_decide_eq_true checked
    subst row
    obtain ⟨_, _, admitted⟩ := edge
    cases admitted with
    | update =>
      let n : Package (universal .compatible) (some .update, .entry) .entry live :=
        stayPackage (terminal_of_ne_pending (by decide))
      exact ⟨n, updateReceipt (n := n) rfl rfl, rfl⟩
    | retry => exact nomatch bound.1
  next =>
    have same : row = retryRow := of_decide_eq_true checked
    subst row
    obtain ⟨_, _, admitted⟩ := edge
    cases admitted with
    | update => exact nomatch bound.1
    | retry =>
      let n : Package (universal .compatible) (some (.retry 9), .waiting) .pending live :=
        primaryPackage (terminal_of_ne_pending (by decide))
      exact ⟨n, retryReceipt (n := n) (.primary .compatible) rfl rfl rfl rfl, rfl⟩
  next => cases checked

private def fixtureValidator : Validator (universal .compatible) where
  checkInit := checkEntry
  initSound := by
    intro node cut binding accepted
    unfold checkEntry at accepted
    split at accepted
    · exact ⟨rfl, rfl, rfl⟩
    · cases accepted
  checkStep := fun cut binding _ row => checkRow cut binding row
  stepSound := fun bound accepted => checkRow_sound bound accepted

theorem empty_path_checks_initial_cut :
    let path : Path (model .compatible) (some .update, .entry) (some .update, .entry) := .nil _
    fixtureValidator.accepts path .entry live [] = true ∧
      fixtureValidator.accepts path .pending live [] = false ∧ observe .pending ≠ .entry :=
  ⟨rfl, rfl, fun same => nomatch same⟩

def replayedRows : List (Row (model .compatible)) :=
  (replay (scheduledNormalizer .compatible) compatibleSelector (refusalRetry .compatible) .entry live
    ⟨rfl, rfl, rfl⟩).val

theorem replay_exact_rows : replayedRows = [refusalRow, retryRow] := rfl

theorem replay_validation_controls :
    let path := refusalRetry .compatible
    fixtureValidator.accepts path .entry live replayedRows = true ∧
      fixtureValidator.accepts path .entry live [{refusalRow with binding := spare}, retryRow] = false ∧
      fixtureValidator.accepts path .entry live
        [refusalRow, {retryRow with call := ⟨.retry 9, failure⟩}] = false :=
  ⟨rfl, rfl, rfl⟩

/-- info: 'Minerva.Experiments.ContinuationNormalizationControls.admin_rank' depends on axioms: [propext] -/
#guard_msgs in
#print axioms admin_rank

/-- info: 'Minerva.Experiments.ContinuationNormalizationControls.pinned_refusal_retry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms pinned_refusal_retry

/-- info: 'Minerva.Experiments.ContinuationNormalizationControls.failing_universal_refusal_retry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms failing_universal_refusal_retry

/-- info: 'Minerva.Experiments.ContinuationNormalizationControls.compatible_universal_back' depends on axioms: [propext] -/
#guard_msgs in
#print axioms compatible_universal_back

/-- info: 'Minerva.Experiments.ContinuationNormalizationControls.compatible_endpoints_unjoinable' does not depend on any axioms -/
#guard_msgs in
#print axioms compatible_endpoints_unjoinable

/-- info: 'Minerva.Experiments.ContinuationNormalizationControls.rebind_endpoint_coverage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rebind_endpoint_coverage

/-- info: 'Minerva.Experiments.ContinuationNormalizationControls.rebind_only_ownership_fails' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rebind_only_ownership_fails

/-- info: 'Minerva.Experiments.ContinuationNormalizationControls.same_endpoint_distinct_transport' depends on axioms: [propext] -/
#guard_msgs in
#print axioms same_endpoint_distinct_transport

/-- info: 'Minerva.Experiments.ContinuationNormalizationControls.executor_may_return_other_outcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms executor_may_return_other_outcome

/-- info: 'Minerva.Experiments.ContinuationNormalizationControls.empty_path_checks_initial_cut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms empty_path_checks_initial_cut

/-- info: 'Minerva.Experiments.ContinuationNormalizationControls.replay_exact_rows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms replay_exact_rows

/-- info: 'Minerva.Experiments.ContinuationNormalizationControls.replay_validation_controls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms replay_validation_controls

end Minerva.Experiments.ContinuationNormalizationControls
