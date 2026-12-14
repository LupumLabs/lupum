import Minerva.Transition.Composition

set_option autoImplicit false

/-!
# Exact finite continuations at a supplied cut

A fixed signature and admission rule specify the protocol. A full call uses canonical
occurrence and resource identities. Equality of calls is Lean equality of the dependent
record, including its request and tagged return. A model must connect those canonical
identities to the same concrete completion and its ownership update. These are semantic
premises on the adapter. A region can restrict the concrete cuts and bindings it certifies.

A mode selects raw administrative records independently of visible coverage. Every
selected valid record must preserve observation at every reached cut and have an
operational transport. Every such transport must preserve the certified region and
satisfy the binding checks. A nonempty continuation also requires normalization progress.
-/

namespace Minerva.Experiments.TypedContinuation

open Minerva.Transition
open MinervaOrder.Spine

universe u

structure Signature where
  Protocol : Type u
  Req : Protocol → Type u
  Ret : {p : Protocol} → Req p → Type u
  next : {p : Protocol} → (request : Req p) → Ret request → Option Protocol
  Obs : Type u
  Occurrence : Type u

variable {I : Signature.{u}}

abbrev Node (I : Signature.{u}) := Option I.Protocol × I.Obs

structure Call (I : Signature.{u}) (p : I.Protocol) where
  occurrence : I.Occurrence
  request : I.Req p
  returned : I.Ret request

def Call.target {p : I.Protocol} (call : Call I p) (observation : I.Obs) : Node I :=
  (I.next call.request call.returned, observation)

/-- A model supplies one admission version, immediate concrete steps and binding semantics.
`transports` describes the actual possible transports of the given silent execution.
`checkedTransport` and `ownership` check the relevant identities, lineage and lifecycle.
`admit` includes request construction from the exact protocol context and caller inputs. -/
structure Model (I : Signature.{u}) where
  Cut : Type u
  Binding : Type u
  Admin : Type u
  Transport : Type u
  silent : LTS Cut Admin
  transports : Cut → Binding → RecordedEdges Cut Admin → Transport → Binding → Prop
  checkedTransport : Node I → Cut → Binding → RecordedEdges Cut Admin → Transport → Binding → Prop
  observe : Cut → I.Obs
  invariant : Node I → Cut → Binding → Prop
  admit : {p : I.Protocol} → I.Obs → Call I p → I.Obs → Prop
  visible : {p : I.Protocol} → Cut → Call I p → Cut → Prop
  ownership : {p : I.Protocol} → Cut → Binding → Call I p → Cut → Binding → Prop

variable {M : Model I}

def Related (M : Model I) (node : Node I) (cut : M.Cut) (binding : M.Binding) : Prop :=
  M.observe cut = node.2 ∧ M.invariant node cut binding

structure Edge (M : Model I) (p : I.Protocol) (sourceObs : I.Obs) where
  call : Call I p
  observation : I.Obs
  admitted : M.admit sourceObs call observation

def Edge.target {p : I.Protocol} {o : I.Obs} (edge : Edge M p o) : Node I :=
  edge.call.target edge.observation

inductive Path (M : Model I) : Node I → Node I → Type u where
  | nil (node : Node I) : Path M node node
  | cons {p : I.Protocol} {o : I.Obs} {finish : Node I} (edge : Edge M p o)
      (tail : Path M edge.target finish) : Path M (some p, o) finish

def Path.length {a z : Node I} : Path M a z → Nat
  | .nil _ => 0
  | .cons _ tail => tail.length + 1

/-- No call can start at a terminal return. -/
theorem terminal_path {o : I.Obs} {z : Node I} (path : Path M (none, o) z) :
    z = (none, o) ∧ path.length = 0 := by
  cases path
  exact ⟨rfl, rfl⟩

/-- An actual silent execution and its particular operational binding transport. -/
structure Segment (M : Model I) (s : M.Cut) (b : M.Binding) where
  edges : RecordedEdges M.Cut M.Admin
  valid : RecordedEdges.Valid M.silent s edges
  transport : M.Transport
  binding : M.Binding
  moved : M.transports s b edges transport binding

abbrev Segment.finish {s : M.Cut} {b : M.Binding} (segment : Segment M s b) :=
  RecordedEdges.finish s segment.edges

/-- A universal instance identifies `permits` with all operational paths to a normal form.
The coverage proof supplies transports even for paths that defeat a subsequent call. -/
structure Mode (M : Model I) where
  permits : Node I → M.Cut → M.Binding → RecordedEdges M.Cut M.Admin → Prop
  covers : ∀ {a s b}, Related M a s b → ∀ edges, RecordedEdges.Valid M.silent s edges →
    permits a s b edges → ∃ transport binding, M.transports s b edges transport binding
  sound : ∀ {a s b}, Related M a s b → (seg : Segment M s b) → permits a s b seg.edges →
    M.checkedTransport a s b seg.edges seg.transport seg.binding ∧
      Related M a seg.finish seg.binding
  preserves : ∀ {a s b}, Related M a s b → ∀ edges, RecordedEdges.Valid M.silent s edges →
    permits a s b edges → ∀ entry ∈ edges, M.observe entry.2 = a.2

/-- Operational data for one normalization choice. Its soundness uses the source
relation carried by a lift or trace. -/
structure Package (mode : Mode M) (a : Node I) (s : M.Cut) (b : M.Binding)
    extends Segment M s b where
  allowed : mode.permits a s b edges

variable {mode : Mode M}

abbrev Package.finish {a : Node I} {s : M.Cut} {b : M.Binding} (n : Package mode a s b) :=
  n.toSegment.finish

theorem Package.checked {a : Node I} {s : M.Cut} {b : M.Binding} (n : Package mode a s b)
    (bound : Related M a s b) :
    M.checkedTransport a s b n.edges n.transport n.binding ∧ Related M a n.finish n.binding :=
  mode.sound bound n.toSegment n.allowed

/-- Every cut reached during this erased record has the certified source observation. -/
theorem Package.preserves {a : Node I} {s : M.Cut} {b : M.Binding} (n : Package mode a s b)
    (bound : Related M a s b) : ∀ entry ∈ n.edges, M.observe entry.2 = a.2 :=
  mode.preserves bound n.edges n.valid n.allowed

/-- Progress is stated on raw operational paths, before any transport certificate is chosen. -/
def Progress (mode : Mode M) (a : Node I) (s : M.Cut) (b : M.Binding) : Prop :=
  ∃ edges, RecordedEdges.Valid M.silent s edges ∧ mode.permits a s b edges

theorem progress_iff_package {a : Node I} {s : M.Cut} {b : M.Binding}
    (bound : Related M a s b) : Progress mode a s b ↔ Nonempty (Package mode a s b) := by
  constructor
  · rintro ⟨edges, valid, allowed⟩
    obtain ⟨transport, binding, moved⟩ := mode.covers bound edges valid allowed
    exact ⟨⟨⟨edges, valid, transport, binding, moved⟩, allowed⟩⟩
  · rintro ⟨n⟩
    exact ⟨n.edges, n.valid, n.allowed⟩

/-- A receipt certifies the visible step at the normalized boundary and the invariant at
the actual return's index. The enclosing lift or trace certifies the pre-normalization source. -/
structure Receipt {p : I.Protocol} {o : I.Obs} {s : M.Cut} {b : M.Binding}
    (edge : Edge M p o) (n : Package mode (some p, o) s b) where
  actual : Call I p
  reached : M.Cut
  binding : M.Binding
  stepped : M.visible n.finish actual reached
  exactCall : actual = edge.call
  ownership : M.ownership n.finish n.binding actual reached binding
  observed : M.observe reached = edge.observation
  successor : M.invariant (actual.target (M.observe reached)) reached binding

variable {p : I.Protocol} {o : I.Obs} {s : M.Cut} {b : M.Binding}
  {edge : Edge M p o} {n : Package mode (some p, o) s b}

theorem Receipt.target_eq (r : Receipt edge n) :
    r.actual.target (M.observe r.reached) = edge.target :=
  congrArg₂ Call.target r.exactCall r.observed

theorem Receipt.related (r : Receipt edge n) : Related M edge.target r.reached r.binding :=
  r.target_eq ▸ (show Related M (r.actual.target (M.observe r.reached)) r.reached r.binding
    from ⟨rfl, r.successor⟩)

def Back (mode : Mode M) : Prop :=
  ∀ {p o s b}, Related M (some p, o) s b → (edge : Edge M p o) →
    Progress mode (some p, o) s b ∧
      ∀ n : Package mode (some p, o) s b, Nonempty (Receipt edge n)

/-- A lift certifies its supplied cut and binding, including for the empty path.
At each edge the environment chooses any permitted package, and the tail starts
at the receipt's actual returned cut and binding. -/
def Lift (mode : Mode M) {a z : Node I} (path : Path M a z) (s : M.Cut) (b : M.Binding) : Prop :=
  match path with
  | .nil node => Related M node s b
  | .cons (p := p) (o := o) edge tail =>
    Related M (some p, o) s b ∧ Nonempty (Package mode (some p, o) s b) ∧
      ∀ n : Package mode (some p, o) s b,
        ∃ r : Receipt edge n, Lift mode tail r.reached r.binding

theorem Lift.related_start {a z : Node I} {path : Path M a z} (lifted : Lift mode path s b) :
    Related M a s b := by
  cases path with
  | nil => exact lifted
  | cons => exact lifted.1

def EveryPath (mode : Mode M) : Prop :=
  ∀ {a z s b}, Related M a s b → (path : Path M a z) → Lift mode path s b

theorem back_iff_everyPath : Back mode ↔ EveryPath mode := by
  constructor
  · intro back a z s b bound path
    induction path generalizing s b with
    | nil => exact bound
    | cons edge tail ih =>
      obtain ⟨progress, localBack⟩ := back bound edge
      refine ⟨bound, (progress_iff_package bound).mp progress, fun n => ?_⟩
      obtain ⟨r⟩ := localBack n
      exact ⟨r, ih r.related⟩
  · intro allPaths p o s b bound edge
    have one := allPaths bound (.cons edge (.nil _))
    obtain ⟨_, progress, handles⟩ := one
    refine ⟨(progress_iff_package bound).mpr progress, fun n => ?_⟩
    obtain ⟨r, _⟩ := handles n
    exact ⟨r⟩

/-- One observed row retains the exact administrative path and transport and the full
actual call. Its final two fields are the next row's concrete source and binding. -/
structure Row (M : Model I) where
  edges : RecordedEdges M.Cut M.Admin
  transport : M.Transport
  normalizedBinding : M.Binding
  call : (p : I.Protocol) × Call I p
  reached : M.Cut
  binding : M.Binding

def Receipt.row (r : Receipt edge n) : Row M :=
  ⟨n.edges, n.transport, n.binding, ⟨p, r.actual⟩, r.reached, r.binding⟩

/-- An exact log certifies its supplied cut and binding, even when it has no rows.
Each recorded step joins its actual target to the certified source of the tail. -/
inductive Trace (mode : Mode M) :
    {a z : Node I} → Path M a z → M.Cut → M.Binding → List (Row M) → Prop where
  | nil {a s b} (bound : Related M a s b) : Trace mode (.nil a) s b []
  | cons {p o z s b} {edge : Edge M p o} {tail : Path M edge.target z} {rows}
      (bound : Related M (some p, o) s b) (n : Package mode (some p, o) s b)
      (checked : M.checkedTransport (some p, o) s b n.edges n.transport n.binding ∧
        Related M (some p, o) n.finish n.binding)
      (preserved : ∀ entry ∈ n.edges, M.observe entry.2 = o)
      (r : Receipt edge n) (rest : Trace mode tail r.reached r.binding rows) :
      Trace mode (.cons edge tail) s b (r.row :: rows)

theorem Trace.related_start {a z : Node I} {path : Path M a z} {rows : List (Row M)}
    (trace : Trace mode path s b rows) : Related M a s b := by
  cases trace with
  | nil bound => exact bound
  | cons bound _ _ _ _ _ => exact bound

theorem Trace.head_preserves {z : Node I} {tail : Path M edge.target z} {row : Row M} {rows}
    (trace : Trace mode (.cons edge tail) s b (row :: rows)) :
    ∀ entry ∈ row.edges, M.observe entry.2 = o := by
  cases trace with
  | cons _ _ _ preserved _ _ => exact preserved

theorem Trace.length_eq {a z : Node I} {path : Path M a z} {rows : List (Row M)}
    (trace : Trace mode path s b rows) : rows.length = path.length := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg (· + 1) ih

def Row.finish (s : M.Cut) (b : M.Binding) (rows : List (Row M)) : M.Cut × M.Binding :=
  rows.foldl (fun _ row => (row.reached, row.binding)) (s, b)

theorem Trace.related_finish {a z : Node I} {path : Path M a z} {rows : List (Row M)}
    (trace : Trace mode path s b rows) :
    Related M z (Row.finish s b rows).1 (Row.finish s b rows).2 := by
  induction trace with
  | nil bound => exact bound
  | cons _ _ _ _ _ _ ih => exact ih

/-- Semantic existence of one complete trace only eliminates witnesses into a proposition. -/
theorem trace_exists_of_lift {a z : Node I} (path : Path M a z) (s : M.Cut) (b : M.Binding)
    (lifted : Lift mode path s b) :
    ∃ rows, Trace mode path s b rows := by
  induction path generalizing s b with
  | nil => exact ⟨[], .nil lifted⟩
  | cons edge tail ih =>
    obtain ⟨bound, ⟨n⟩, handles⟩ := lifted
    obtain ⟨r, rest⟩ := handles n
    obtain ⟨rows, valid⟩ := ih _ _ rest
    exact ⟨r.row :: rows, .cons bound n (n.checked bound) (n.preserves bound) r valid⟩

/-- A validator's successful local check must certify the exact row it was given.
Initialization and step checking are soundness assumptions on the supplied checker. -/
structure Validator (mode : Mode M) where
  checkInit : Node I → M.Cut → M.Binding → Bool
  initSound : ∀ {a s b}, checkInit a s b = true → Related M a s b
  checkStep : {p : I.Protocol} → {o : I.Obs} → M.Cut → M.Binding → Edge M p o → Row M → Bool
  stepSound : ∀ {p o s b} {edge : Edge M p o} {row}, Related M (some p, o) s b →
    checkStep s b edge row = true →
    ∃ (n : Package mode (some p, o) s b) (r : Receipt edge n), r.row = row

private def Validator.checkRows (v : Validator mode) {a z : Node I} (path : Path M a z)
    (s : M.Cut) (b : M.Binding) (rows : List (Row M)) : Bool :=
  match path with
  | .nil _ => rows.isEmpty
  | .cons edge tail =>
    match rows with
    | [] => false
    | row :: rest => v.checkStep s b edge row && v.checkRows tail row.reached row.binding rest

private theorem Validator.trace_of_checkedRows (v : Validator mode) {a z : Node I} (path : Path M a z)
    (s : M.Cut) (b : M.Binding) (rows : List (Row M)) (bound : Related M a s b)
    (accepted : v.checkRows path s b rows = true) : Trace mode path s b rows := by
  induction path generalizing s b rows with
  | nil =>
    cases rows with
    | nil => exact .nil bound
    | cons row rows => cases accepted
  | cons edge tail ih =>
    cases rows with
    | nil => cases accepted
    | cons row rows =>
      change (v.checkStep s b edge row && v.checkRows tail row.reached row.binding rows) = true at accepted
      cases ok : v.checkStep s b edge row <;> rw [ok] at accepted
      · cases accepted
      · obtain ⟨n, r, rfl⟩ := v.stepSound bound ok
        exact .cons bound n (n.checked bound) (n.preserves bound) r (ih _ _ _ r.related accepted)

/-- Check the supplied initial cut and binding once, then validate the ordered rows. -/
def Validator.accepts (v : Validator mode) {a z : Node I} (path : Path M a z)
    (s : M.Cut) (b : M.Binding) (rows : List (Row M)) : Bool :=
  match v.checkInit a s b with
  | false => false
  | true => v.checkRows path s b rows

theorem Validator.accepts_empty (v : Validator mode) (a : Node I) (s : M.Cut) (b : M.Binding) :
    v.accepts (.nil a) s b [] = v.checkInit a s b := by
  unfold Validator.accepts
  cases v.checkInit a s b <;> rfl

/-- Acceptance certifies the supplied initial boundary and its complete observed trace. -/
theorem Validator.validate_observed (v : Validator mode) {a z : Node I} (path : Path M a z)
    (s : M.Cut) (b : M.Binding) (rows : List (Row M))
    (accepted : v.accepts path s b rows = true) : Related M a s b ∧ Trace mode path s b rows := by
  unfold Validator.accepts at accepted
  cases initialized : v.checkInit a s b <;> rw [initialized] at accepted
  · cases accepted
  · have bound := v.initSound initialized
    exact ⟨bound, v.trace_of_checkedRows path s b rows bound accepted⟩

/-- The normalizer and selector receive a preselected recorded edge, including its expected
return. An online scheduler that acts before observing the return needs a separate contract
restricting its inputs (or a proof that its choices are independent of the future return). -/
def Normalizer (mode : Mode M) :=
  ∀ {p o s b}, Related M (some p, o) s b → Edge M p o → Package mode (some p, o) s b

/-- The selector must produce a matching physical step for every permitted package. -/
def Selector (mode : Mode M) :=
  ∀ {p o s b}, Related M (some p, o) s b → (edge : Edge M p o) →
    (n : Package mode (some p, o) s b) → Receipt edge n

theorem back_of_selector (normalize : Normalizer mode) (select : Selector mode) : Back mode := by
  intro p o s b bound edge
  let n := normalize bound edge
  exact ⟨⟨n.edges, n.valid, n.allowed⟩, fun chosen => ⟨select bound edge chosen⟩⟩

/-- This recursion returns concrete rows and their soundness proof. Executable replay
of an implementation requires executable implementations of both supplied operations. -/
def replay (normalize : Normalizer mode) (select : Selector mode) {a z : Node I}
    (path : Path M a z) (s : M.Cut) (b : M.Binding) (bound : Related M a s b) :
    { rows : List (Row M) // Trace mode path s b rows } :=
  match path with
  | .nil _ => ⟨[], .nil bound⟩
  | .cons edge tail =>
    let n := normalize bound edge
    let r := select bound edge n
    let rest := replay normalize select tail r.reached r.binding r.related
    ⟨r.row :: rest.val, .cons bound n (n.checked bound) (n.preserves bound) r rest.property⟩

/-! One signature distinguishes returns for two requests at the same protocol index.
A refusal puts its full word into the next index. -/
namespace Retry

inductive Protocol where
  | initial | retry (word : UInt32)

inductive Request : Protocol → Type where
  | update : Request .initial
  | cancel : Request .initial
  | retry (word : UInt32) : Request (.retry word)

inductive Return : {p : Protocol} → Request p → Type where
  | refused (word : UInt32) : Return .update
  | cancelled : Return .cancel
  | finished (word : UInt32) : Return (.retry word)

def signature : Signature where
  Protocol := Protocol
  Req := Request
  Ret := Return
  next := fun _ result => match result with
    | .refused word => some (.retry word)
    | .cancelled | .finished _ => none
  Obs := Unit
  Occurrence := Nat

theorem exact_retry_request (word : UInt32) (request : Request (.retry word)) :
    request = .retry word := by
  cases request
  rfl

def refusal (word : UInt32) : Call signature .initial := ⟨(0 : Nat), .update, .refused word⟩
def retry (word : UInt32) : Call signature (.retry word) := ⟨(1 : Nat), .retry word, .finished word⟩

/-- The first return types the second request in the same path theorem. -/
def refusal_retry (M : Model signature) (word : UInt32) (first : M.admit () (refusal word) ())
    (second : M.admit () (retry word) ()) : Path M (some .initial, ()) (none, ()) :=
  .cons ⟨_, (), first⟩ (.cons ⟨_, (), second⟩ (.nil _))

end Retry

namespace SilentExcursion

def signature : Signature := { Retry.signature with Obs := Bool }

/-- An administrative step toggles the observed bit. Bindings are unchanged throughout. -/
def model : Model signature where
  Cut := Bool
  Binding := Unit
  Admin := Unit
  Transport := Unit
  silent := ⟨fun start _ reached => reached = !start⟩
  transports := fun _ b _ _ b' => b' = b
  checkedTransport := fun _ _ b _ _ b' => b' = b
  observe := id
  invariant := fun _ _ _ => True
  admit := fun _ _ _ => True
  visible := fun start _ reached => reached = start
  ownership := fun _ b _ _ b' => b' = b

def source : Node signature := (some Retry.Protocol.initial, false)

def roundTrip : Segment model false () :=
  ⟨[((), true), ((), false)], ⟨rfl, rfl, trivial⟩, (), (), rfl⟩

def cancel : Edge model Retry.Protocol.initial false :=
  ⟨⟨(0 : Nat), .cancel, .cancelled⟩, false, trivial⟩

def row : Row model := ⟨roundTrip.edges, (), (), ⟨_, cancel.call⟩, false, ()⟩

/-- The record returns to the same physical cut. Its transport and visible completion pass. -/
theorem endpoint_checks : roundTrip.finish = false ∧
    model.checkedTransport source false () roundTrip.edges () () ∧
    Related model source roundTrip.finish () ∧ model.visible roundTrip.finish cancel.call row.reached ∧
    model.ownership roundTrip.finish () cancel.call row.reached row.binding ∧
    Related model cancel.target row.reached row.binding := ⟨rfl, rfl, ⟨rfl, trivial⟩, rfl, rfl, rfl, trivial⟩

/-- The first recorded cut observes true. This prevents both permission and trace certification. -/
theorem rejected (mode : Mode model) : ¬ mode.permits source false () roundTrip.edges ∧
    ¬ Trace mode (.cons cancel (.nil _)) false () [row] := by
  have changed : ¬ (∀ entry ∈ roundTrip.edges, model.observe entry.2 = source.2) := by
    intro same
    exact nomatch (show true = false from same ((), true) (.head _))
  exact ⟨fun allowed => changed (mode.preserves (show Related model source false () from ⟨rfl, trivial⟩)
    roundTrip.edges roundTrip.valid allowed), fun trace => changed trace.head_preserves⟩

/-- This mode checks the endpoint and every recorded destination. Its input cut can
therefore be unrelated when the caller supplies a nonempty administrative record. -/
def destinations : Mode model where
  permits := fun a s _ edges => model.observe (RecordedEdges.finish s edges) = a.2 ∧
    ∀ entry ∈ edges, model.observe entry.2 = a.2
  covers := by
    intro a s b bound edges valid allowed
    exact ⟨(), b, rfl⟩
  sound := fun _ seg allowed => ⟨seg.moved, allowed.1, trivial⟩
  preserves := fun _ _ _ allowed => allowed.2

/-- The actual silent step reaches false from true and is permitted at this input. -/
def fromTrue : Package destinations source true () where
  toSegment := ⟨[((), false)], ⟨rfl, trivial⟩, (), (), rfl⟩
  allowed := ⟨rfl, by
    intro entry mem
    cases mem with
    | head => rfl
    | tail _ mem => cases mem⟩

def atFalse : Receipt cancel fromTrue := ⟨cancel.call, false, (), rfl, rfl, rfl, rfl, trivial⟩

theorem fromTrue_checks : model.checkedTransport source true () fromTrue.edges () () ∧
    Related model source fromTrue.finish fromTrue.binding ∧
    (∀ entry ∈ fromTrue.edges, model.observe entry.2 = source.2) ∧
    Trace destinations (.nil cancel.target) atFalse.reached atFalse.binding [] :=
  ⟨rfl, ⟨rfl, trivial⟩, fromTrue.allowed.2, .nil atFalse.related⟩

/-- Even a permitted record with a certified destination cannot repair the supplied start. -/
theorem unrelated_start_rejected :
    ¬ Trace destinations (.cons cancel (.nil _)) true () [atFalse.row] ∧
    ¬ Trace destinations (.nil source) true () [] ∧
    ¬ Lift destinations (.cons cancel (.nil _)) true () ∧
    ¬ Lift destinations (.nil source) true () := by
  have unrelated : ¬ Related model source true () := fun h => nomatch (show true = false from h.1)
  exact ⟨fun trace => unrelated trace.related_start, fun trace => unrelated trace.related_start,
    fun lifted => unrelated lifted.related_start, fun lifted => unrelated lifted.related_start⟩

end SilentExcursion
end Minerva.Experiments.TypedContinuation

/-- info: 'Minerva.Experiments.TypedContinuation.terminal_path' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.terminal_path

/-- info: 'Minerva.Experiments.TypedContinuation.Package.checked' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Package.checked

/-- info: 'Minerva.Experiments.TypedContinuation.Package.preserves' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Package.preserves

/-- info: 'Minerva.Experiments.TypedContinuation.progress_iff_package' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.progress_iff_package

/-- info: 'Minerva.Experiments.TypedContinuation.Receipt.target_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Receipt.target_eq

/-- info: 'Minerva.Experiments.TypedContinuation.Receipt.related' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Receipt.related

/-- info: 'Minerva.Experiments.TypedContinuation.Lift.related_start' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Lift.related_start

/-- info: 'Minerva.Experiments.TypedContinuation.back_iff_everyPath' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.back_iff_everyPath

/-- info: 'Minerva.Experiments.TypedContinuation.Trace.related_start' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Trace.related_start

/-- info: 'Minerva.Experiments.TypedContinuation.Trace.head_preserves' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Trace.head_preserves

/-- info: 'Minerva.Experiments.TypedContinuation.Trace.length_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Trace.length_eq

/-- info: 'Minerva.Experiments.TypedContinuation.Trace.related_finish' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Trace.related_finish

/-- info: 'Minerva.Experiments.TypedContinuation.trace_exists_of_lift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.trace_exists_of_lift

/-- info: 'Minerva.Experiments.TypedContinuation.Validator.accepts' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Validator.accepts

/-- info: 'Minerva.Experiments.TypedContinuation.Validator.accepts_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Validator.accepts_empty

/-- info: 'Minerva.Experiments.TypedContinuation.Validator.validate_observed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Validator.validate_observed

/-- info: 'Minerva.Experiments.TypedContinuation.back_of_selector' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.back_of_selector

/-- info: 'Minerva.Experiments.TypedContinuation.replay' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.replay

/-- info: 'Minerva.Experiments.TypedContinuation.Retry.exact_retry_request' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Retry.exact_retry_request

/-- info: 'Minerva.Experiments.TypedContinuation.Retry.refusal_retry' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.Retry.refusal_retry

/-- info: 'Minerva.Experiments.TypedContinuation.SilentExcursion.endpoint_checks' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.SilentExcursion.endpoint_checks

/-- info: 'Minerva.Experiments.TypedContinuation.SilentExcursion.rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.SilentExcursion.rejected

/-- info: 'Minerva.Experiments.TypedContinuation.SilentExcursion.fromTrue_checks' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.SilentExcursion.fromTrue_checks

/-- info: 'Minerva.Experiments.TypedContinuation.SilentExcursion.unrelated_start_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.TypedContinuation.SilentExcursion.unrelated_start_rejected
