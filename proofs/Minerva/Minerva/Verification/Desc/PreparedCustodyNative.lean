import Minerva.Verification.Desc.PreparedCustody

/-! A conditional native interpretation of the local commit instructions.
`Vector` denotes a native Vec value, not its header address. `observe` must read
the actual initialized elements, capacity, data address and allocation lifetime.
The two primitive laws are explicit native assumptions; source projection does
not prove them. No law assumes the result of the whole commit. Their endpoint
observations do not exclude transient allocation/free or establish a peak bound. -/

namespace Minerva.Verification.Desc.PreparedCustody.Native

open Aeneas Aeneas.Std Result affectio
open Desc.Prepared

structure Observation where
  initialized : Payload
  element : Backing.Element
  capacity : Nat
  dataAddress : Nat
  lifetime : Option Token

/-- Empty capacity has no backing address obligation. Positive capacity uses the
existing positive-layout Platform model, including length-zero allocated Vecs. -/
def Observation.Matches (observed : Observation) (cell : Cell) : Prop :=
  observed.initialized = cell.payload ∧ observed.element = cell.buffer.element ∧
    observed.capacity = cell.buffer.storage.capacity ∧ observed.lifetime = cell.token ∧
    ∀ address capacity addressPositive capacityPositive,
      cell.buffer.storage = .allocated address capacity addressPositive capacityPositive →
      observed.dataAddress = address

theorem Observation.matches_write {observed : Observation} {cell : Cell}
    (related : observed.Matches cell) (payload : Payload) :
    ({ observed with initialized := payload } : Observation).Matches (cell.write payload) :=
  ⟨rfl, related.2.1, related.2.2.1, related.2.2.2.1, related.2.2.2.2⟩

/-- The outer allocation and each initialized nested prefix are distinct fields. -/
structure StateTable (Vector : Type) where
  outer : Vector
  prefixes : List Vector

structure Store (Vector : Type) where
  resources : StateTable Vector
  leases : Vector
  trace : Vector

structure Outcome (Vector : Type) where
  history : Vector
  views : List Vector
  resource : List Vector
  trace : Vector

structure Entry (Vector : Type) where
  store : Store Vector
  nextPrefix : Vector
  nextTrace : Vector
  outcome : Outcome Vector
  frame : List Vector

structure Receipt (Vector : Type) where
  value : desc.prepared.Receipt
  retiredPrefix : Vector
  retiredTrace : Vector
  outcome : Outcome Vector

structure Exit (Vector : Type) where
  storeValue : desc.Store
  store : Store Vector
  receipt : Receipt Vector
  frame : List Vector

def Store.Attaches {Vector : Type} (observe : Vector → Observation)
    (native : Store Vector) (fields : StoreFields) : Prop :=
  (observe native.resources.outer).Matches fields.resources ∧
    (observe native.leases).Matches fields.leases ∧
    List.Forall₂ (fun vector cell => (observe vector).Matches cell)
      native.resources.prefixes fields.prefixes ∧
    (observe native.trace).Matches fields.trace

def Outcome.Attaches {Vector : Type} (observe : Vector → Observation)
    (native : Outcome Vector) (fields : OutcomeFields) : Prop :=
  (observe native.history).Matches fields.history ∧
    List.Forall₂ (fun vector cell => (observe vector).Matches cell) native.views fields.views ∧
    List.Forall₂ (fun vector cell => (observe vector).Matches cell) native.resource fields.resource ∧
    (observe native.trace).Matches fields.trace

/-- Field paths are fixed before executing. In particular nextPrefix and the
optional outcome resource cannot be exchanged merely because payloads agree. -/
def Entry.Attaches {Vector : Type} (observe : Vector → Observation)
    (native : Entry Vector) (fields : PreparedCustody.Entry) : Prop :=
  native.store.Attaches observe fields.store ∧
    (observe native.nextPrefix).Matches fields.nextPrefix ∧
    (observe native.nextTrace).Matches fields.nextTrace ∧
    native.outcome.Attaches observe fields.outcome ∧
    List.Forall₂ (fun vector cell => (observe vector).Matches cell) native.frame fields.frame

def Receipt.Attaches {Vector : Type} (observe : Vector → Observation)
    (native : Receipt Vector) (fields : ReceiptFields) : Prop :=
  (observe native.retiredPrefix).Matches fields.retiredPrefix ∧
    (observe native.retiredTrace).Matches fields.retiredTrace ∧
    native.outcome.Attaches observe fields.outcome

def Exit.Attaches {Vector : Type} (observe : Vector → Observation)
    (native : Exit Vector) (fields : PreparedCustody.Exit) : Prop :=
  native.store.Attaches observe fields.store ∧
    native.receipt.Attaches observe fields.receipt ∧
    List.Forall₂ (fun vector cell => (observe vector).Matches cell) native.frame fields.frame

def Store.vectors {Vector : Type} (store : Store Vector) : List Vector :=
  [store.resources.outer, store.leases] ++ store.resources.prefixes ++ [store.trace]

def Outcome.vectors {Vector : Type} (outcome : Outcome Vector) : List Vector :=
  [outcome.history] ++ outcome.views ++ outcome.resource ++ [outcome.trace]

def Entry.vectors {Vector : Type} (entry : Entry Vector) : List Vector :=
  entry.store.vectors ++ [entry.nextPrefix, entry.nextTrace] ++ entry.outcome.vectors ++ entry.frame

def Receipt.vectors {Vector : Type} (receipt : Receipt Vector) : List Vector :=
  [receipt.retiredPrefix, receipt.retiredTrace] ++ receipt.outcome.vectors

def Exit.vectors {Vector : Type} (result : Exit Vector) : List Vector :=
  result.store.vectors ++ result.receipt.vectors ++ result.frame

theorem Store.Attaches.vectors {Vector : Type} {observe : Vector → Observation}
    {native : Store Vector} {fields : StoreFields} (attached : native.Attaches observe fields) :
    List.Forall₂ (fun vector cell => (observe vector).Matches cell) native.vectors fields.cells := by
  apply List.rel_append
  · apply List.rel_append
    · exact .cons attached.1 (.cons attached.2.1 .nil)
    · exact attached.2.2.1
  · exact .cons attached.2.2.2 .nil

theorem Outcome.Attaches.vectors {Vector : Type} {observe : Vector → Observation}
    {native : Outcome Vector} {fields : OutcomeFields} (attached : native.Attaches observe fields) :
    List.Forall₂ (fun vector cell => (observe vector).Matches cell) native.vectors fields.cells := by
  apply List.rel_append
  · apply List.rel_append
    · apply List.rel_append
      · exact .cons attached.1 .nil
      · exact attached.2.1
    · exact attached.2.2.1
  · exact .cons attached.2.2.2 .nil

theorem Entry.Attaches.vectors {Vector : Type} {observe : Vector → Observation}
    {native : Entry Vector} {fields : PreparedCustody.Entry}
    (attached : native.Attaches observe fields) :
    List.Forall₂ (fun vector cell => (observe vector).Matches cell) native.vectors fields.cells := by
  apply List.rel_append
  · apply List.rel_append
    · exact List.rel_append (Store.Attaches.vectors (observe := observe) attached.1)
        (.cons attached.2.1 (.cons attached.2.2.1 .nil))
    · exact Outcome.Attaches.vectors (observe := observe) attached.2.2.2.1
  · exact attached.2.2.2.2

theorem Receipt.Attaches.vectors {Vector : Type} {observe : Vector → Observation}
    {native : Receipt Vector} {fields : ReceiptFields}
    (attached : native.Attaches observe fields) :
    List.Forall₂ (fun vector cell => (observe vector).Matches cell) native.vectors fields.cells := by
  apply List.rel_append
  · exact .cons attached.1 (.cons attached.2.1 .nil)
  · exact Outcome.Attaches.vectors (observe := observe) attached.2.2

theorem Exit.Attaches.vectors {Vector : Type} {observe : Vector → Observation}
    {native : Exit Vector} {fields : PreparedCustody.Exit}
    (attached : native.Attaches observe fields) :
    List.Forall₂ (fun vector cell => (observe vector).Matches cell) native.vectors fields.cells := by
  apply List.rel_append
  · exact List.rel_append (Store.Attaches.vectors (observe := observe) attached.1)
      (Receipt.Attaches.vectors (observe := observe) attached.2.1)
  · exact attached.2.2

/-- Observed user-buffer capacity only: no allocator metadata, stack/RSS, CPU,
preparation peak or transient primitive allocations are included. -/
def payloadBytes {Vector : Type} (platform : Platform) (observe : Vector → Observation)
    (vectors : List Vector) : Nat :=
  (vectors.map (fun vector => (observe vector).capacity *
    (platform.layout (observe vector).element).size)).sum

theorem payloadBytes_attached {Vector : Type} (platform : Platform)
    (observe : Vector → Observation) {vectors : List Vector} {cells : List Cell}
    (attached : List.Forall₂ (fun vector cell => (observe vector).Matches cell) vectors cells) :
    payloadBytes platform observe vectors = Backing.payloadBytes platform (cells.map Cell.buffer) := by
  induction attached with
  | nil => rfl
  | cons related tail ih =>
    simpa only [payloadBytes, Backing.payloadBytes, List.map_cons, List.sum_cons,
      Backing.bytes, related.2.1, related.2.2.1] using congrArg
        (fun remaining => Backing.bytes platform _ + remaining) ih

/-- Local typed primitive interpretation. The indexed State replace returns the
displaced nested owner and preserves the outer allocation; it cannot drop it.
Both laws are conditional on actual native observations and safe indices. -/
structure Primitives (Vector : Type) where
  observe : Vector → Observation
  writeLease : Vector → Usize → U64 → Result Vector
  replaceState : StateTable Vector → Usize → desc.State → Vector →
    Result (StateTable Vector × desc.State × Vector)
  lease_spec : ∀ vector values index value,
    (observe vector).initialized = .leases values → index.val < values.val.length →
    ∃ written, writeLease vector index value = ok written ∧
      observe written = { observe vector with initialized := .leases (values.set index value) }
  state_spec : ∀ table values index value incomingPrefix,
    (observe table.outer).initialized = .states values →
    (observe incomingPrefix).initialized = .booleans value.prefix →
    ∀ sameLength : table.prefixes.length = values.val.length,
      ∀ within : index.val < table.prefixes.length,
    ∃ written, replaceState table index value incomingPrefix =
        ok (written, values.val[index.val]'(by omega), table.prefixes[index.val]'within) ∧
      observe written.outer =
        { observe table.outer with initialized := .states (values.set index value) } ∧
      written.prefixes = table.prefixes.set index.val incomingPrefix

/-- Execute only the three projected local instructions and aggregate moves.
The displaced owners remain locals until Receipt construction. This is a native
interpretation, not a claim that source inspection establishes native adequacy. -/
def execute {Vector : Type} (primitives : Primitives Vector)
    (prepared : desc.prepared.Prepared) (entry : Entry Vector) : Result (Exit Vector) := do
  let leases ← primitives.writeLease entry.store.leases prepared.renewed.key prepared.renewed.lease
  let (resources, retiredState, retiredPrefix) ← primitives.replaceState entry.store.resources
    prepared.renewed.key prepared.state entry.nextPrefix
  let retiredTrace := entry.store.trace
  let store : Store Vector := ⟨resources, leases, entry.nextTrace⟩
  let value : desc.prepared.Receipt :=
    { outcome := prepared.outcome
      owner := if prepared.outcome.resource.isSome then some prepared.renewed else none
      retired_state := retiredState
      retired_trace := prepared.store.trace }
  let written : desc.Store :=
    { prepared.store with
      resources := prepared.store.resources.set prepared.renewed.key prepared.state
      leases := prepared.store.leases.set prepared.renewed.key prepared.renewed.lease
      trace := prepared.trace }
  ok ⟨written, store, ⟨value, retiredPrefix, retiredTrace, entry.outcome⟩, entry.frame⟩

private theorem forall₂_set {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (related : List.Forall₂ R xs ys) (index : Nat) (x : α) (y : β) (new : R x y) :
    List.Forall₂ R (xs.set index x) (ys.set index y) := by
  induction related generalizing index with
  | nil => simp
  | cons head tail ih =>
    cases index with
    | zero => exact .cons new tail
    | succ index => exact .cons head (ih index)

/-- Exact attachment is derived from entry observations and two local primitive
laws. No exit relation or whole-commit native simulation is assumed. -/
theorem execute_refines {Vector : Type} (primitives : Primitives Vector)
    (prepared : desc.prepared.Prepared) (native : Entry Vector)
    (fields : PreparedCustody.Entry) (fits : fields.Fits prepared)
    (bounds : Bounds prepared) (attached : native.Attaches primitives.observe fields) :
    ∃ result, execute primitives prepared native = ok result ∧
      result.Attaches primitives.observe
        (commit prepared fields (PreparedCustody.Entry.key_bounds fits bounds)) ∧
      result.receipt.value = retained prepared bounds ∧
      result.storeValue = committed prepared := by
  have leaseValue : (primitives.observe native.store.leases).initialized =
      .leases prepared.store.leases := attached.1.2.1.1.trans fits.1.2.1
  obtain ⟨leases, leaseCall, leaseObserved⟩ :=
    primitives.lease_spec native.store.leases prepared.store.leases
      prepared.renewed.key prepared.renewed.lease leaseValue bounds.lease
  have stateValue : (primitives.observe native.store.resources.outer).initialized =
      .states prepared.store.resources := attached.1.1.1.trans fits.1.1
  have prefixValue : (primitives.observe native.nextPrefix).initialized =
      .booleans prepared.state.prefix := attached.2.1.1.trans fits.2.1
  have lengths : native.store.resources.prefixes.length = prepared.store.resources.val.length :=
    attached.1.2.2.1.length_eq.trans fits.1.2.2.1.length_eq
  have within : prepared.renewed.key.val < native.store.resources.prefixes.length := by
    simpa [lengths] using bounds.state
  obtain ⟨resources, stateCall, stateObserved, statePrefixes⟩ :=
    primitives.state_spec native.store.resources prepared.store.resources
      prepared.renewed.key prepared.state native.nextPrefix stateValue prefixValue lengths within
  let value : desc.prepared.Receipt :=
    { outcome := prepared.outcome
      owner := if prepared.outcome.resource.isSome then some prepared.renewed else none
      retired_state := prepared.store.resources.val[prepared.renewed.key.val]
      retired_trace := prepared.store.trace }
  refine ⟨⟨committed prepared, ⟨resources, leases, native.nextTrace⟩,
    ⟨value, native.store.resources.prefixes[prepared.renewed.key.val], native.store.trace,
      native.outcome⟩, native.frame⟩, ?_, ?_, ?_, rfl⟩
  · simp [execute, leaseCall, stateCall, committed, value]
  · refine ⟨⟨?_, ?_, ?_, attached.2.2.1⟩,
      ⟨?_, attached.1.2.2.2, attached.2.2.2.1⟩, attached.2.2.2.2⟩
    · change (primitives.observe resources.outer).Matches
        (fields.store.resources.write
          (.states (prepared.store.resources.set prepared.renewed.key prepared.state)))
      rw [stateObserved]
      exact Observation.matches_write attached.1.1 _
    · change (primitives.observe leases).Matches
        (fields.store.leases.write
          (.leases (prepared.store.leases.set prepared.renewed.key prepared.renewed.lease)))
      rw [leaseObserved]
      exact Observation.matches_write attached.1.2.1 _
    · change List.Forall₂ _ resources.prefixes
        (fields.store.prefixes.set prepared.renewed.key.val fields.nextPrefix)
      rw [statePrefixes]
      exact forall₂_set attached.1.2.2.1 _ _ _ attached.2.1
    · exact attached.1.2.2.1.get within (PreparedCustody.Entry.key_bounds fits bounds)
  · cases resource : prepared.outcome.resource <;> simp [value, retained, resource]

/-- The same ordinary Receipt and final exclusive Store writeback satisfy the
actual generated commit equation. Intermediate native writes are not identified
with the generated index back-functions. -/
theorem execute_generated {Vector : Type} (primitives : Primitives Vector)
    (prepared : desc.prepared.Prepared) (native : Entry Vector)
    (fields : PreparedCustody.Entry) (fits : fields.Fits prepared)
    (bounds : Bounds prepared) (attached : native.Attaches primitives.observe fields) :
    ∃ result, execute primitives prepared native = ok result ∧
      result.Attaches primitives.observe
        (commit prepared fields (PreparedCustody.Entry.key_bounds fits bounds)) ∧
      desc.prepared.Prepared.commit prepared =
        ok (result.receipt.value, { prepared with store := result.storeValue }) := by
  obtain ⟨result, call, attached, receipt, written⟩ :=
    execute_refines primitives prepared native fields fits bounds attached
  exact ⟨result, call, attached, by rw [receipt, written]; exact commit_eq prepared bounds⟩

/-- Global exclusive custody is an entry condition and is preserved for the
specific output fields already related to the local native interpretation. -/
theorem execute_custody {Vector : Type} (primitives : Primitives Vector)
    (prepared : desc.prepared.Prepared) (native : Entry Vector)
    (fields : PreparedCustody.Entry) (fits : fields.Fits prepared)
    (bounds : Bounds prepared) (attached : native.Attaches primitives.observe fields)
    {platform : Platform} {owns : Token → Backing.Storage → Prop}
    (custody : Custody platform owns fields.cells) :
    ∃ result, execute primitives prepared native = ok result ∧
      result.Attaches primitives.observe
        (commit prepared fields (PreparedCustody.Entry.key_bounds fits bounds)) ∧
      desc.prepared.Prepared.commit prepared =
        ok (result.receipt.value, { prepared with store := result.storeValue }) ∧
      Custody platform owns
        (commit prepared fields (PreparedCustody.Entry.key_bounds fits bounds)).cells := by
  obtain ⟨result, call, attached, generated⟩ :=
    execute_generated primitives prepared native fields fits bounds attached
  exact ⟨result, call, attached, generated,
    custody.commit fits (PreparedCustody.Entry.key_bounds fits bounds)⟩

/-- Under field attachment and exclusive entry custody, the interpreted native
endpoint has exactly the same total user-buffer payload capacity. This is an
endpoint observation, not an allocation-free trace or peak bound. -/
theorem execute_payload_bytes {Vector : Type} (primitives : Primitives Vector)
    (prepared : desc.prepared.Prepared) (native : Entry Vector)
    (fields : PreparedCustody.Entry) (fits : fields.Fits prepared)
    (bounds : Bounds prepared) (attached : native.Attaches primitives.observe fields)
    {platform : Platform} {owns : Token → Backing.Storage → Prop}
    (custody : Custody platform owns fields.cells) :
    ∃ result, execute primitives prepared native = ok result ∧
      payloadBytes platform primitives.observe result.vectors =
        payloadBytes platform primitives.observe native.vectors := by
  obtain ⟨result, call, exitAttached, _, _⟩ :=
    execute_custody primitives prepared native fields fits bounds attached custody
  refine ⟨result, call, ?_⟩
  rw [payloadBytes_attached platform primitives.observe (Exit.Attaches.vectors exitAttached),
    payloadBytes_attached platform primitives.observe (Entry.Attaches.vectors attached)]
  exact commit_payload_bytes platform prepared fields (PreparedCustody.Entry.key_bounds fits bounds)

/-- One fixed native field cannot realize two different live allocation births. -/
theorem Observation.matches_same_lifetime {observed : Observation} {left right : Cell}
    (first : observed.Matches left) (second : observed.Matches right) :
    left.token = right.token := first.2.2.2.1.symm.trans second.2.2.2.1

/-- Source projection selects the bounded interpreted recipe. Unsupported
recipes have no interpretation rather than acquiring a whole-commit rule. -/
def interpret {Vector : Type} (input : Contact.Program) (primitives : Primitives Vector)
    (prepared : desc.prepared.Prepared) (entry : Entry Vector) : Option (Result (Exit Vector)) :=
  if Contact.check input then some (execute primitives prepared entry) else none

theorem interpret_accepted {Vector : Type} (input : Contact.Program)
    (accepted : Contact.check input = true) (primitives : Primitives Vector)
    (prepared : desc.prepared.Prepared) (entry : Entry Vector) :
    interpret input primitives prepared entry = some (execute primitives prepared entry) := by
  simp only [interpret, accepted, ↓reduceIte]

/-- The native preparation operation is external at this cut. Its actual
successful middle is consumed once; administrative denial never calls commit.
This does not identify native Heap with a supplied reservation factory. -/
def invoke {Vector Error : Type} (primitives : Primitives Vector)
    (prepare : Result (core.result.Result (desc.prepared.Prepared × Entry Vector) Error)) :
    Result (core.result.Result (Exit Vector) Error) := do
  let construction ← prepare
  match construction with
  | .Err reason => ok (.Err reason)
  | .Ok (prepared, entry) => do
    let result ← execute primitives prepared entry
    ok (.Ok result)

theorem invoke_denied {Vector Error : Type} (primitives : Primitives Vector) (reason : Error) :
    invoke primitives (ok (.Err reason)) = ok (.Err reason) := rfl

theorem invoke_middle {Vector Error : Type} (primitives : Primitives Vector)
    (prepare : Result (core.result.Result (desc.prepared.Prepared × Entry Vector) Error))
    (prepared : desc.prepared.Prepared) (entry : Entry Vector)
    (returned : prepare = ok (.Ok (prepared, entry))) :
    invoke primitives prepare = (do
      let result ← execute primitives prepared entry
      ok (.Ok result)) := by
  simp only [invoke, returned, bind_tc_ok]

end Minerva.Verification.Desc.PreparedCustody.Native

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Observation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Observation

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Observation.Matches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Observation.Matches

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Observation.matches_write' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Observation.matches_write

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.StateTable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.StateTable

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Store' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Store

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Outcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Outcome

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Entry' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Entry

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Receipt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Receipt

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Exit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Exit

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Store.Attaches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Store.Attaches

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Outcome.Attaches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Outcome.Attaches

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Entry.Attaches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Entry.Attaches

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Receipt.Attaches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Receipt.Attaches

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Exit.Attaches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Exit.Attaches

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Store.vectors' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Store.vectors

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Outcome.vectors' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Outcome.vectors

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Entry.vectors' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Entry.vectors

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Receipt.vectors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Receipt.vectors

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Exit.vectors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Exit.vectors

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Store.Attaches.vectors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Store.Attaches.vectors

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Outcome.Attaches.vectors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Outcome.Attaches.vectors

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Entry.Attaches.vectors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Entry.Attaches.vectors

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Receipt.Attaches.vectors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Receipt.Attaches.vectors

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Exit.Attaches.vectors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Exit.Attaches.vectors

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.payloadBytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.payloadBytes

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.payloadBytes_attached' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.payloadBytes_attached

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Primitives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Primitives

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.execute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.execute

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.execute_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.execute_refines

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.execute_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.execute_generated

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.execute_custody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.execute_custody

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.execute_payload_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.execute_payload_bytes

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.Observation.matches_same_lifetime' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.Observation.matches_same_lifetime

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.interpret' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.interpret

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.interpret_accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.interpret_accepted

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.invoke' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.invoke

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.invoke_denied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.invoke_denied

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Native.invoke_middle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Native.invoke_middle
