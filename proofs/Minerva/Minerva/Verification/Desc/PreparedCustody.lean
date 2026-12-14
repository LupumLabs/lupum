import Desc.PreparedBacking

/-! Field-indexed custody at the actual prepared commit cut.
The initialized payload is the existing generated value. Backing and lifetime
tokens are additional native interpretation data, never recovered from payload
equality. Local primitive realization is separate from this finite move model. -/

namespace Minerva.Verification.Desc.PreparedCustody

open Aeneas Aeneas.Std Result affectio
open Desc.Prepared

abbrev Platform := Backing.Platform

/-- Allocation births are distinct even when an address is reused later. -/
structure Token where
  birth : Nat
  deriving DecidableEq

/-- Initialized vector elements; nested ownership is inventoried separately. -/
inductive Payload where
  | booleans (values : alloc.vec.Vec Bool)
  | events (values : alloc.vec.Vec desc.Event)
  | packets (values : alloc.vec.Vec desc.Packet)
  | states (values : alloc.vec.Vec desc.State)
  | leases (values : alloc.vec.Vec U64)

def Payload.shape : Payload → Buffers.Shape
  | .booleans values => .booleans values.val.length
  | .events values => .events values.val.length
  | .packets values => .packets values.val.length
  | .states values => .states values.val.length
  | .leases values => .leases values.val.length

/-- One actual owned vector field, including its initialized contents. -/
structure Cell where
  payload : Payload
  buffer : Backing.Buffer
  token : Option Token

/-- Local vector interpretation. Platform layouts have strictly positive size.
`owns` is the external per-object native realization, not a commit assumption. -/
def Cell.Valid (platform : Platform) (owns : Token → Backing.Storage → Prop)
    (cell : Cell) : Prop :=
  Backing.Supports cell.payload.shape cell.buffer ∧ Backing.Valid platform cell.buffer ∧
    (cell.token = none ↔ cell.buffer.storage = .empty) ∧
    ∀ token, cell.token = some token → owns token cell.buffer.storage

/-- Change initialized elements without changing the outer vector allocation. -/
def Cell.write (cell : Cell) (payload : Payload) : Cell := { cell with payload }

def Cell.stamp (cell : Cell) : Backing.Buffer × Option Token := (cell.buffer, cell.token)

theorem Cell.write_stamp (cell : Cell) (payload : Payload) :
    (cell.write payload).stamp = cell.stamp := rfl

theorem Cell.zero_capacity {platform : Platform} {owns : Token → Backing.Storage → Prop}
    {cell : Cell} (valid : cell.Valid platform owns)
    (zero : cell.buffer.storage.capacity = 0) : cell.token = none := by
  apply valid.2.2.1.mpr
  cases storage : cell.buffer.storage with
  | empty => rfl
  | allocated address capacity addressPositive capacityPositive =>
    simp [storage, Backing.Storage.capacity] at zero
    omega

structure StoreFields where
  resources : Cell
  leases : Cell
  prefixes : List Cell
  trace : Cell

structure OutcomeFields where
  history : Cell
  views : List Cell
  resource : List Cell
  trace : Cell

structure Entry where
  store : StoreFields
  nextPrefix : Cell
  nextTrace : Cell
  outcome : OutcomeFields
  frame : List Cell

structure ReceiptFields where
  retiredPrefix : Cell
  retiredTrace : Cell
  outcome : OutcomeFields

structure Exit where
  store : StoreFields
  receipt : ReceiptFields
  frame : List Cell

def StoreFields.cells (store : StoreFields) : List Cell :=
  [store.resources, store.leases] ++ store.prefixes ++ [store.trace]

def OutcomeFields.cells (outcome : OutcomeFields) : List Cell :=
  [outcome.history] ++ outcome.views ++ outcome.resource ++ [outcome.trace]

def Entry.cells (entry : Entry) : List Cell :=
  entry.store.cells ++ [entry.nextPrefix, entry.nextTrace] ++ entry.outcome.cells ++ entry.frame

def ReceiptFields.cells (receipt : ReceiptFields) : List Cell :=
  [receipt.retiredPrefix, receipt.retiredTrace] ++ receipt.outcome.cells

def Exit.cells (result : Exit) : List Cell :=
  result.store.cells ++ result.receipt.cells ++ result.frame

/-- Exact ordinary native field paths; list indices distinguish nested owners. -/
inductive Location where
  | storeResources | storeLeases | storePrefix (index : Nat) | storeTrace
  | nextPrefix | nextTrace
  | preparedHistory | preparedView (index : Nat) | preparedResource | preparedTrace
  | retiredPrefix | retiredTrace
  | receiptHistory | receiptView (index : Nat) | receiptResource | receiptTrace
  | frame (index : Nat)
  deriving DecidableEq

def Entry.at (entry : Entry) : Location → Option Cell
  | .storeResources => some entry.store.resources
  | .storeLeases => some entry.store.leases
  | .storePrefix i => entry.store.prefixes[i]?
  | .storeTrace => some entry.store.trace
  | .nextPrefix => some entry.nextPrefix
  | .nextTrace => some entry.nextTrace
  | .preparedHistory => some entry.outcome.history
  | .preparedView i => entry.outcome.views[i]?
  | .preparedResource => entry.outcome.resource[0]?
  | .preparedTrace => some entry.outcome.trace
  | .frame i => entry.frame[i]?
  | _ => none

def Exit.at (result : Exit) : Location → Option Cell
  | .storeResources => some result.store.resources
  | .storeLeases => some result.store.leases
  | .storePrefix i => result.store.prefixes[i]?
  | .storeTrace => some result.store.trace
  | .retiredPrefix => some result.receipt.retiredPrefix
  | .retiredTrace => some result.receipt.retiredTrace
  | .receiptHistory => some result.receipt.outcome.history
  | .receiptView i => result.receipt.outcome.views[i]?
  | .receiptResource => result.receipt.outcome.resource[0]?
  | .receiptTrace => some result.receipt.outcome.trace
  | .frame i => result.frame[i]?
  | _ => none

def StoreFields.Fits (fields : StoreFields) (store : desc.Store) : Prop :=
  fields.resources.payload = .states store.resources ∧
  fields.leases.payload = .leases store.leases ∧
  List.Forall₂ (fun cell state => cell.payload = .booleans state.prefix)
    fields.prefixes store.resources.val ∧ fields.trace.payload = .events store.trace

def OutcomeFields.Fits (fields : OutcomeFields) (outcome : desc.Outcome) : Prop :=
  fields.history.payload = .packets outcome.history ∧
  List.Forall₂ (fun cell packet => cell.payload = .booleans packet.view.prefix)
    fields.views outcome.history.val ∧
  List.Forall₂ (fun cell state => cell.payload = .booleans state.prefix)
    fields.resource outcome.resource.toList ∧ fields.trace.payload = .events outcome.trace

def Entry.Fits (entry : Entry) (prepared : desc.prepared.Prepared) : Prop :=
  entry.store.Fits prepared.store ∧ entry.nextPrefix.payload = .booleans prepared.state.prefix ∧
  entry.nextTrace.payload = .events prepared.trace ∧ entry.outcome.Fits prepared.outcome

def ReceiptFields.Fits (fields : ReceiptFields) (receipt : desc.prepared.Receipt) : Prop :=
  fields.retiredPrefix.payload = .booleans receipt.retired_state.prefix ∧
  fields.retiredTrace.payload = .events receipt.retired_trace ∧ fields.outcome.Fits receipt.outcome

theorem Entry.key_bounds {entry : Entry} {prepared : desc.prepared.Prepared}
    (fits : entry.Fits prepared) (bounds : Bounds prepared) :
    prepared.renewed.key.val < entry.store.prefixes.length := by
  rw [fits.1.2.2.1.length_eq]
  exact bounds.state

/-- Scalar lease update changes initialized elements, not the lease Vec backing. -/
def writeLease (prepared : desc.prepared.Prepared) (store : StoreFields) : StoreFields :=
  { store with leases := (store.leases.write
      (.leases (prepared.store.leases.set prepared.renewed.key prepared.renewed.lease))) }

/-- Local indexed replace: the old nested owner is returned, never discarded. -/
def replaceState (prepared : desc.prepared.Prepared) (store : StoreFields)
    (next : Cell) (within : prepared.renewed.key.val < store.prefixes.length) :
    StoreFields × Cell :=
  ({ store with
      resources := (store.resources.write
        (.states (prepared.store.resources.set prepared.renewed.key prepared.state)))
      prefixes := store.prefixes.set prepared.renewed.key.val next },
    store.prefixes[prepared.renewed.key.val])

/-- Local trace replace retains the displaced vector as its second result. -/
def replaceTrace (store : StoreFields) (next : Cell) : StoreFields × Cell :=
  ({ store with trace := next }, store.trace)

/-- Moving Outcome changes its owning location; all nested fields are retained. -/
def moveOutcome (outcome : OutcomeFields) : OutcomeFields := outcome

/-- Concrete source order: lease write, state replace, trace replace, receipt move.
The branch controlling the scalar returned handle appears in the generated erasure. -/
def commit (prepared : desc.prepared.Prepared) (entry : Entry)
    (within : prepared.renewed.key.val < entry.store.prefixes.length) : Exit :=
  let leased := writeLease prepared entry.store
  let (written, retiredPrefix) := replaceState prepared leased entry.nextPrefix within
  let (written, retiredTrace) := replaceTrace written entry.nextTrace
  ⟨written, ⟨retiredPrefix, retiredTrace, moveOutcome entry.outcome⟩, entry.frame⟩

theorem commit_next_prefix (prepared : desc.prepared.Prepared) (entry : Entry)
    (within : prepared.renewed.key.val < entry.store.prefixes.length) :
    (commit prepared entry within).store.prefixes[prepared.renewed.key.val]? =
      some entry.nextPrefix := by
  simp [commit, writeLease, replaceState, replaceTrace, within]

theorem commit_retired_prefix (prepared : desc.prepared.Prepared) (entry : Entry)
    (within : prepared.renewed.key.val < entry.store.prefixes.length) :
    (commit prepared entry within).receipt.retiredPrefix =
      entry.store.prefixes[prepared.renewed.key.val] := rfl

theorem commit_trace_assignment (prepared : desc.prepared.Prepared) (entry : Entry)
    (within : prepared.renewed.key.val < entry.store.prefixes.length) :
    (commit prepared entry within).store.trace = entry.nextTrace ∧
      (commit prepared entry within).receipt.retiredTrace = entry.store.trace := ⟨rfl, rfl⟩

theorem commit_outcome_assignment (prepared : desc.prepared.Prepared) (entry : Entry)
    (within : prepared.renewed.key.val < entry.store.prefixes.length) :
    (commit prepared entry within).receipt.outcome = entry.outcome := rfl

theorem commit_outer_backing (prepared : desc.prepared.Prepared) (entry : Entry)
    (within : prepared.renewed.key.val < entry.store.prefixes.length) :
    (commit prepared entry within).store.resources.stamp = entry.store.resources.stamp ∧
      (commit prepared entry within).store.leases.stamp = entry.store.leases.stamp := ⟨rfl, rfl⟩

theorem commit_frame (prepared : desc.prepared.Prepared) (entry : Entry)
    (within : prepared.renewed.key.val < entry.store.prefixes.length) :
    (commit prepared entry within).frame = entry.frame := rfl

private theorem forall₂_set {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (related : List.Forall₂ R xs ys) (index : Nat) (x : α) (y : β) (new : R x y) :
    List.Forall₂ R (xs.set index x) (ys.set index y) := by
  induction related generalizing index with
  | nil => simp
  | cons head tail ih =>
    cases index with
    | zero => exact .cons new tail
    | succ index => exact .cons head (ih index)

/-- The exact returned fields fit the actual generated store and receipt, including
the displaced initialized vectors. The returned Prepared is only store writeback. -/
theorem commit_fits {prepared : desc.prepared.Prepared} {entry : Entry}
    (fits : entry.Fits prepared) (bounds : Bounds prepared) :
    let result := commit prepared entry (Entry.key_bounds fits bounds)
    result.store.Fits (committed prepared) ∧ result.receipt.Fits (retained prepared bounds) := by
  dsimp only
  refine ⟨⟨rfl, rfl, ?_, fits.2.2.1⟩, ?_, fits.1.2.2.2, fits.2.2.2⟩
  · change List.Forall₂ (fun cell state => cell.payload = .booleans state.prefix)
      (entry.store.prefixes.set prepared.renewed.key.val entry.nextPrefix)
      (prepared.store.resources.val.set prepared.renewed.key.val prepared.state)
    exact forall₂_set fits.1.2.2.1 _ _ _ fits.2.1
  · exact fits.1.2.2.1.get (Entry.key_bounds fits bounds) bounds.state

/-- The two outer vector allocations are unchanged by scalar/element updates.
Nested prefix allocations move independently of that outer initialized update. -/
theorem commit_outer_shapes {prepared : desc.prepared.Prepared} {entry : Entry}
    (fits : entry.Fits prepared) (within : prepared.renewed.key.val < entry.store.prefixes.length) :
    (commit prepared entry within).store.resources.payload.shape = entry.store.resources.payload.shape ∧
      (commit prepared entry within).store.leases.payload.shape = entry.store.leases.payload.shape := by
  simp [commit, writeLease, replaceState, replaceTrace, Cell.write, Payload.shape,
    fits.1.1, fits.1.2.1]

/-- Exact allocation descriptors and lifetime tokens, with multiplicity. -/
def stamps (cells : List Cell) : List (Backing.Buffer × Option Token) := cells.map Cell.stamp

theorem commit_stamps (prepared : desc.prepared.Prepared) (entry : Entry)
    (within : prepared.renewed.key.val < entry.store.prefixes.length) :
    (stamps (commit prepared entry within).cells).Perm (stamps entry.cells) := by
  classical
  have replaced := (Buffers.replacement entry.store.prefixes prepared.renewed.key.val
    entry.nextPrefix within).map Cell.stamp
  apply List.perm_iff_count.mpr
  intro stamp
  have count := List.perm_iff_count.mp replaced stamp
  simp only [List.map_append, List.map_cons, List.map_nil] at count
  simp only [commit, writeLease, replaceState, replaceTrace, moveOutcome, Exit.cells,
    Entry.cells, StoreFields.cells, ReceiptFields.cells, stamps, List.map_append,
    List.map_cons, List.map_nil, Cell.write_stamp, List.count_append, List.count_cons,
    List.count_nil] at count ⊢
  omega

def tokens (cells : List Cell) : List Token := cells.filterMap Cell.token

theorem commit_tokens (prepared : desc.prepared.Prepared) (entry : Entry)
    (within : prepared.renewed.key.val < entry.store.prefixes.length) :
    (tokens (commit prepared entry within).cells).Perm (tokens entry.cells) := by
  simpa [tokens, stamps, List.filterMap_map, Cell.stamp] using
    (commit_stamps prepared entry within).filterMap (fun stamp => stamp.2)

/-- Endpoint lifetime-token membership is conserved independently of payload
equality. This finite census says nothing about transient primitive effects. -/
theorem commit_token_iff (prepared : desc.prepared.Prepared) (entry : Entry)
    (within : prepared.renewed.key.val < entry.store.prefixes.length) (token : Token) :
    token ∈ tokens (commit prepared entry within).cells ↔ token ∈ tokens entry.cells :=
  (commit_tokens prepared entry within).mem_iff

/-- Payload length/type and exact allocation identity form the validity signature. -/
def Cell.signature (cell : Cell) : Buffers.Shape × Backing.Buffer × Option Token :=
  (cell.payload.shape, cell.buffer, cell.token)

theorem Cell.valid_of_signature_eq {platform : Platform}
    {owns : Token → Backing.Storage → Prop} {before after : Cell}
    (same : after.signature = before.signature) (valid : before.Valid platform owns) :
    after.Valid platform owns := by
  simp only [Cell.signature, Prod.mk.injEq] at same
  rcases same with ⟨shape, buffer, token⟩
  simpa only [Cell.Valid, Backing.Supports, shape, buffer, token] using valid

def signatures (cells : List Cell) : List (Buffers.Shape × Backing.Buffer × Option Token) :=
  cells.map Cell.signature

/-- Even the initialized type/length attached to each allocation is preserved. -/
theorem commit_signatures {prepared : desc.prepared.Prepared} {entry : Entry}
    (fits : entry.Fits prepared)
    (within : prepared.renewed.key.val < entry.store.prefixes.length) :
    (signatures (commit prepared entry within).cells).Perm (signatures entry.cells) := by
  classical
  have shapes := commit_outer_shapes fits within
  have resourceSignature :
      (entry.store.resources.write
        (.states (prepared.store.resources.set prepared.renewed.key prepared.state))).signature =
        entry.store.resources.signature := by
    exact Prod.ext shapes.1 rfl
  have leaseSignature :
      (entry.store.leases.write
        (.leases (prepared.store.leases.set prepared.renewed.key prepared.renewed.lease))).signature =
        entry.store.leases.signature := by
    exact Prod.ext shapes.2 rfl
  have replaced := (Buffers.replacement entry.store.prefixes prepared.renewed.key.val
    entry.nextPrefix within).map Cell.signature
  apply List.perm_iff_count.mpr
  intro signature
  have count := List.perm_iff_count.mp replaced signature
  simp only [List.map_append, List.map_cons, List.map_nil] at count
  simp only [commit, writeLease, replaceState, replaceTrace, moveOutcome, Exit.cells,
    Entry.cells, StoreFields.cells, ReceiptFields.cells, signatures, List.map_append,
    List.map_cons, List.map_nil, resourceSignature, leaseSignature, List.count_append,
    List.count_cons, List.count_nil] at count ⊢
  omega

/-- Global ownership is per allocation occurrence, including every retained frame.
Neither equal payloads nor coincident addresses collapse lifetime identities. -/
structure Custody (platform : Platform) (owns : Token → Backing.Storage → Prop)
    (cells : List Cell) : Prop where
  valid : ∀ cell ∈ cells, cell.Valid platform owns
  exclusive : (cells.map Cell.buffer).Pairwise (Backing.Disjoint platform)
  unique : (tokens cells).Nodup

theorem Custody.commit {platform : Platform} {owns : Token → Backing.Storage → Prop}
    {prepared : desc.prepared.Prepared} {entry : Entry} (fits : entry.Fits prepared)
    (within : prepared.renewed.key.val < entry.store.prefixes.length)
    (custody : Custody platform owns entry.cells) :
    Custody platform owns (PreparedCustody.commit prepared entry within).cells := by
  have order := commit_signatures fits within
  have buffers : ((PreparedCustody.commit prepared entry within).cells.map Cell.buffer).Perm
      (entry.cells.map Cell.buffer) := by
    simpa only [signatures, List.map_map, Cell.signature, Function.comp_def] using
      order.map (fun signature => signature.2.1)
  refine ⟨?_, custody.exclusive.perm buffers.symm (fun separate => Backing.disjoint_symm separate),
    (commit_tokens prepared entry within).nodup_iff.mpr custody.unique⟩
  intro cell member
  have present : cell.signature ∈ signatures entry.cells :=
    order.mem_iff.mp (List.mem_map.mpr ⟨cell, member, rfl⟩)
  obtain ⟨previous, previousMember, same⟩ := List.mem_map.mp present
  exact Cell.valid_of_signature_eq same.symm (custody.valid previous previousMember)

/-- Empty descriptors need no allocation owner; all positive storage has its
specific lifetime witness from the entry interpretation. -/
def StorageOwned (owns : Token → Backing.Storage → Prop) (storage : Backing.Storage) : Prop :=
  storage = .empty ∨ ∃ token, owns token storage

private theorem forall₂_maps {α β γ : Type} {relation : β → γ → Prop}
    (values : List α) (left : α → β) (right : α → γ)
    (pointwise : ∀ value ∈ values, relation (left value) (right value)) :
    List.Forall₂ relation (values.map left) (values.map right) := by
  induction values with
  | nil => exact .nil
  | cons head tail ih =>
    exact .cons (pointwise head (by simp))
      (ih (fun value member => pointwise value (by simp [member])))

/-- This discharges the existing capacity-compatible realization using the exact
computed field assignment. Native attachment and primitive laws remain separate. -/
theorem Custody.realizes {platform : Platform} {owns : Token → Backing.Storage → Prop}
    {cells : List Cell} (custody : Custody platform owns cells) :
    Backing.Realizes platform (StorageOwned owns) (cells.map (fun cell => cell.payload.shape))
      (cells.map Cell.buffer) := by
  refine ⟨forall₂_maps cells _ _ (fun cell member => (custody.valid cell member).1),
    ?_, ?_, custody.exclusive⟩
  · intro buffer member
    obtain ⟨cell, cellMember, same⟩ := List.mem_map.mp member
    subst buffer
    exact (custody.valid cell cellMember).2.1
  · intro buffer member
    obtain ⟨cell, cellMember, same⟩ := List.mem_map.mp member
    subst buffer
    have valid := custody.valid cell cellMember
    cases token : cell.token with
    | none => exact .inl (valid.2.2.1.mp token)
    | some lifetime => exact .inr ⟨lifetime, valid.2.2.2 lifetime token⟩

/-- Endpoint owned payload capacity is conserved at this cut. This counts
actual supplied capacities under the Platform interpretation, not allocator or
process memory, temporary preparation storage, CPU time or a global peak. -/
theorem commit_payload_bytes (platform : Platform) (prepared : desc.prepared.Prepared)
    (entry : Entry) (within : prepared.renewed.key.val < entry.store.prefixes.length) :
    Backing.payloadBytes platform ((commit prepared entry within).cells.map Cell.buffer) =
      Backing.payloadBytes platform (entry.cells.map Cell.buffer) := by
  have order := (commit_stamps prepared entry within).map Prod.fst
  have same := (order.map (Backing.bytes platform)).sum_eq
  simpa only [Backing.payloadBytes, stamps, List.map_map, Function.comp_def, Cell.stamp] using same

private theorem maps_eq_of_forall₂ {α β γ : Type} {relation : α → β → Prop}
    {left : List α} {right : List β} (related : List.Forall₂ relation left right)
    (first : α → γ) (second : β → γ)
    (pointwise : ∀ a b, relation a b → first a = second b) :
    left.map first = right.map second := by
  induction related with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons, pointwise _ _ head, ih]

theorem StoreFields.Fits.shapes {fields : StoreFields} {store : desc.Store}
    (fits : fields.Fits store) :
    fields.cells.map (fun cell => cell.payload.shape) = Buffers.store store := by
  have nested := maps_eq_of_forall₂ fits.2.2.1
    (fun cell => cell.payload.shape) (fun state => Buffers.state state)
    (fun _ _ same => by simp only [same, Payload.shape, Buffers.state])
  simp only [StoreFields.cells, List.map_append, List.map_cons, List.map_nil]
  rw [nested]
  simp only [Buffers.store, fits.1, fits.2.1, fits.2.2.2, Payload.shape]

theorem OutcomeFields.Fits.shapes {fields : OutcomeFields} {outcome : desc.Outcome}
    (fits : fields.Fits outcome) :
    fields.cells.map (fun cell => cell.payload.shape) = Buffers.outcome outcome := by
  have views := maps_eq_of_forall₂ fits.2.1
    (fun cell => cell.payload.shape) (fun packet => Buffers.state packet.view)
    (fun _ _ same => by simp only [same, Payload.shape, Buffers.state])
  have resource := maps_eq_of_forall₂ fits.2.2.1
    (fun cell => cell.payload.shape) (fun state => Buffers.state state)
    (fun _ _ same => by simp only [same, Payload.shape, Buffers.state])
  simp only [OutcomeFields.cells, List.map_append, List.map_cons, List.map_nil]
  rw [views, resource]
  simp only [Buffers.outcome, fits.1, fits.2.2.2, Payload.shape]

theorem Entry.Fits.shapes {entry : Entry} {prepared : desc.prepared.Prepared}
    (fits : entry.Fits prepared) :
    entry.cells.map (fun cell => cell.payload.shape) =
      Buffers.store prepared.store ++ Buffers.prepared prepared ++
        entry.frame.map (fun cell => cell.payload.shape) := by
  simp only [Entry.cells, List.map_append, List.map_cons, List.map_nil]
  rw [StoreFields.Fits.shapes fits.1, OutcomeFields.Fits.shapes fits.2.2.2]
  simp only [fits.2.1, fits.2.2.1, Payload.shape, Buffers.prepared, Buffers.state,
    List.append_assoc]

theorem ReceiptFields.Fits.shapes {fields : ReceiptFields} {receipt : desc.prepared.Receipt}
    (fits : fields.Fits receipt) :
    fields.cells.map (fun cell => cell.payload.shape) = Buffers.receipt receipt := by
  simp only [ReceiptFields.cells, List.map_append, List.map_cons, List.map_nil]
  rw [OutcomeFields.Fits.shapes fits.2.2]
  simp only [fits.1, fits.2.1, Payload.shape, Buffers.receipt, Buffers.state]

/-- The exact source-ordered field assignment realizes the actual generated
Store and ordinary Receipt inventory, including every unchanged frame owner. -/
theorem commit_realizes {platform : Platform} {owns : Token → Backing.Storage → Prop}
    {prepared : desc.prepared.Prepared} {entry : Entry} (fits : entry.Fits prepared)
    (bounds : Bounds prepared) (custody : Custody platform owns entry.cells) :
    let result := commit prepared entry (Entry.key_bounds fits bounds)
    Backing.Realizes platform (StorageOwned owns)
      (Buffers.store (committed prepared) ++ Buffers.receipt (retained prepared bounds) ++
        entry.frame.map (fun cell => cell.payload.shape))
      (result.cells.map Cell.buffer) := by
  dsimp only
  have stored := custody.commit fits (Entry.key_bounds fits bounds)
  have fitted := commit_fits fits bounds
  have shape : (commit prepared entry (Entry.key_bounds fits bounds)).cells.map
      (fun cell => cell.payload.shape) =
      Buffers.store (committed prepared) ++ Buffers.receipt (retained prepared bounds) ++
        entry.frame.map (fun cell => cell.payload.shape) := by
    simp only [Exit.cells, List.map_append, StoreFields.Fits.shapes fitted.1,
      ReceiptFields.Fits.shapes fitted.2, commit_frame, List.append_assoc]
  rw [← shape]
  exact stored.realizes

namespace Contact

/-- Roles decoded from exact typed places, not inferred from equal payloads. -/
inductive Origin where
  | storeLeases | storeResources | storeTrace
  | renewedKey | renewedLease | renewed
  | candidateState | candidateTrace | candidateOutcome | candidateResource
  | displacedState | displacedTrace
  deriving DecidableEq

/-- Each instruction is one local source operation; none denotes whole commit. -/
inductive Operation where
  | leaseWrite (table key value : Origin)
  | stateReplace (table key incoming displaced : Origin)
  | traceReplace (previous incoming displaced : Origin)
  deriving DecidableEq

structure ReceiptArm where
  outcome : Origin
  owner : Option Origin
  retiredState : Origin
  retiredTrace : Origin
  deriving DecidableEq

structure Program where
  operations : List Operation
  resourceGuard : Origin
  someResource : ReceiptArm
  noResource : ReceiptArm
  deriving DecidableEq

def program : Program :=
  { operations :=
      [.leaseWrite .storeLeases .renewedKey .renewedLease,
       .stateReplace .storeResources .renewedKey .candidateState .displacedState,
       .traceReplace .storeTrace .candidateTrace .displacedTrace]
    resourceGuard := .candidateResource
    someResource := ⟨.candidateOutcome, some .renewed, .displacedState, .displacedTrace⟩
    noResource := ⟨.candidateOutcome, none, .displacedState, .displacedTrace⟩ }

def check (input : Program) : Bool := decide (input = program)

theorem check_sound (input : Program) (accepted : check input = true) : input = program :=
  of_decide_eq_true accepted

/-- Native caller roles are separate from the post-guard commit instructions. -/
inductive CallerOrigin where
  | store | sourceProgram | owner | emptyEnvironment | limits
  | preparedSuccess | prepareError | committedReceipt
  deriving DecidableEq

structure Caller where
  prepareArguments : List CallerOrigin
  commitArgument : CallerOrigin
  returnedReceipt : CallerOrigin
  propagatedError : CallerOrigin
  deriving DecidableEq

def caller : Caller :=
  ⟨[.store, .sourceProgram, .owner, .emptyEnvironment, .limits],
    .preparedSuccess, .committedReceipt, .prepareError⟩

def checkCaller (input : Caller) : Bool := decide (input = caller)

theorem checkCaller_sound (input : Caller) (accepted : checkCaller input = true) : input = caller :=
  of_decide_eq_true accepted

end Contact

end Minerva.Verification.Desc.PreparedCustody

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Platform' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Platform

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Token' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Token

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Payload' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Payload

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Payload.shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Payload.shape

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Cell' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Cell

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Cell.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Cell.Valid

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Cell.write' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Cell.write

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Cell.stamp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Cell.stamp

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Cell.write_stamp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Cell.write_stamp

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Cell.zero_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Cell.zero_capacity

/-- info: 'Minerva.Verification.Desc.PreparedCustody.StoreFields' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.StoreFields

/-- info: 'Minerva.Verification.Desc.PreparedCustody.OutcomeFields' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.OutcomeFields

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Entry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Entry

/-- info: 'Minerva.Verification.Desc.PreparedCustody.ReceiptFields' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.ReceiptFields

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Exit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Exit

/-- info: 'Minerva.Verification.Desc.PreparedCustody.StoreFields.cells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.StoreFields.cells

/-- info: 'Minerva.Verification.Desc.PreparedCustody.OutcomeFields.cells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.OutcomeFields.cells

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Entry.cells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Entry.cells

/-- info: 'Minerva.Verification.Desc.PreparedCustody.ReceiptFields.cells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.ReceiptFields.cells

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Exit.cells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Exit.cells

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Location' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Location

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Entry.at' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Entry.at

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Exit.at' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Exit.at

/-- info: 'Minerva.Verification.Desc.PreparedCustody.StoreFields.Fits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.StoreFields.Fits

/-- info: 'Minerva.Verification.Desc.PreparedCustody.OutcomeFields.Fits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.OutcomeFields.Fits

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Entry.Fits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Entry.Fits

/-- info: 'Minerva.Verification.Desc.PreparedCustody.ReceiptFields.Fits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.ReceiptFields.Fits

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Entry.key_bounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Entry.key_bounds

/-- info: 'Minerva.Verification.Desc.PreparedCustody.writeLease' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.writeLease

/-- info: 'Minerva.Verification.Desc.PreparedCustody.replaceState' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.replaceState

/-- info: 'Minerva.Verification.Desc.PreparedCustody.replaceTrace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.replaceTrace

/-- info: 'Minerva.Verification.Desc.PreparedCustody.moveOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.moveOutcome

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_next_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_next_prefix

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_retired_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_retired_prefix

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_trace_assignment' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_trace_assignment

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_outcome_assignment' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_outcome_assignment

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_outer_backing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_outer_backing

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_frame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_frame

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_fits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_fits

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_outer_shapes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_outer_shapes

/-- info: 'Minerva.Verification.Desc.PreparedCustody.stamps' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.stamps

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_stamps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_stamps

/-- info: 'Minerva.Verification.Desc.PreparedCustody.tokens' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.tokens

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_tokens

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_token_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_token_iff

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Cell.signature' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Cell.signature

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Cell.valid_of_signature_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Cell.valid_of_signature_eq

/-- info: 'Minerva.Verification.Desc.PreparedCustody.signatures' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.signatures

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_signatures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_signatures

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Custody' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Custody

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Custody.commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Custody.commit

/-- info: 'Minerva.Verification.Desc.PreparedCustody.StorageOwned' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.StorageOwned

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Custody.realizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Custody.realizes

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_payload_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_payload_bytes

/-- info: 'Minerva.Verification.Desc.PreparedCustody.StoreFields.Fits.shapes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.StoreFields.Fits.shapes

/-- info: 'Minerva.Verification.Desc.PreparedCustody.OutcomeFields.Fits.shapes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.OutcomeFields.Fits.shapes

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Entry.Fits.shapes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Entry.Fits.shapes

/-- info: 'Minerva.Verification.Desc.PreparedCustody.ReceiptFields.Fits.shapes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.ReceiptFields.Fits.shapes

/-- info: 'Minerva.Verification.Desc.PreparedCustody.commit_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.commit_realizes

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Contact.Origin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Contact.Origin

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Contact.Operation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Contact.Operation

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Contact.ReceiptArm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Contact.ReceiptArm

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Contact.Program' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Contact.Program

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Contact.program' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Contact.program

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Contact.check' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Contact.check

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Contact.check_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Contact.check_sound

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Contact.CallerOrigin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Contact.CallerOrigin

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Contact.Caller' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Contact.Caller

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Contact.caller' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Contact.caller

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Contact.checkCaller' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Contact.checkCaller

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Contact.checkCaller_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Contact.checkCaller_sound
