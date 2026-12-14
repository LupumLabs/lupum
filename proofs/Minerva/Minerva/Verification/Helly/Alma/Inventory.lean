import Minerva.Verification.Helly.Alma.HashInputs
import Minerva.Verification.Helly.Alma.Caller

/-! Exact finite inventory extension. A duplicate refusal retains the helper's
replacement map; the enclosing constructor discards that local map. -/

open Aeneas Aeneas.Std Result ControlFlow WP
open Helly.Alma (Digest)
open alma.collab.shared_text
open EpochBasis.Refound (seekDot insertDot Ordered)

namespace Minerva.Verification.Helly.Alma.Inventory

variable {V W : Type}

abbrev InputIter (V : Type) := alma.minerva.metis.dot_fun.iter.DotFunIter V
abbrev Extension (W : Type) := Validation × BindingMap W

/-- Traversal order determines the first duplicate, including equal commitments. -/
def extend (binding : Dot → V → W) (fault : Dot → CollabDeliveryError)
    (held : BindingMap W) : List (Dot × V) → Extension W
  | [] => (.Ok (), held)
  | (identity, payload) :: rest =>
    let next : BindingMap W := ⟨insertDot identity (binding identity payload) held.entries⟩
    match (seekDot identity held.entries).2.1 with
    | some _ => (.Err (fault identity), next)
    | none => extend binding fault next rest

private def step (binding : Dot → V → W) (fault : Dot → CollabDeliveryError)
    (state : BindingMap W × InputIter V) :
    ControlFlow (BindingMap W × InputIter V) (Extension W) :=
  match state.2.inner.remaining with
  | [] => .done (.Ok (), state.1)
  | (identity, payload) :: rest =>
    let next : BindingMap W := ⟨insertDot identity (binding identity payload) state.1.entries⟩
    match (seekDot identity state.1.entries).2.1 with
    | some _ => .done (.Err (fault identity), next)
    | none => .cont (next, ⟨⟨rest⟩⟩)

private theorem loop_exact (binding : Dot → V → W) (fault : Dot → CollabDeliveryError)
    (body : BindingMap W × InputIter V →
      Result (ControlFlow (BindingMap W × InputIter V) (Extension W)))
    (bodyLaw : ∀ state, body state = ok (step binding fault state))
    (held : BindingMap W) (iter : InputIter V) :
    loop body (held, iter) = ok (extend binding fault held iter.inner.remaining) := by
  let target := extend binding fault held iter.inner.remaining
  have total : loop body (held, iter) ⦃ result => result = target ⦄ := by
    apply loop.spec_decr_nat
      (measure := fun state : BindingMap W × InputIter V => state.2.inner.remaining.length)
      (inv := fun state => extend binding fault state.1 state.2.inner.remaining = target)
      (post := fun result => result = target)
    · rintro ⟨map, ⟨⟨remaining⟩⟩⟩ invariant
      rw [bodyLaw]
      cases remaining with
      | nil => simpa [step, extend] using invariant
      | cons entry rest =>
        rcases entry with ⟨identity, payload⟩
        cases found : (seekDot identity map.entries).2.1 with
        | some old => simpa [step, extend, found] using invariant
        | none =>
          simp only [step, found, spec_ok]
          exact ⟨by simpa [extend, found] using invariant, by simp⟩
    · rfl
  obtain ⟨result, execution, same⟩ := spec_imp_exists total
  exact execution.trans (congrArg ok same)

def movementBinding (digest : Digest) (identity : Dot)
    (testimony : _root_.minerva.metis.metathesis.Metathesis) : DocumentBinding :=
  ⟨.Movement, digest (HashInputs.documentBytes identity (.Movement testimony)), none⟩

def cursorBinding (digest : Digest) (station : Std.U32) (identity : Dot)
    (anchor : alma.collab.CursorAnchor) : Array Std.U8 32#usize :=
  digest (HashInputs.cursorBytes identity station anchor)

private theorem movement_body (digest : Digest) (held : BindingMap DocumentBinding)
    (iter : InputIter _root_.minerva.metis.metathesis.Metathesis) :
    extend_movement_bindings_loop.body digest held iter =
      ok (step (movementBinding digest) documentFault (held, iter)) := by
  rcases iter with ⟨⟨remaining⟩⟩
  cases remaining with
  | nil => rfl
  | cons entry rest =>
    rcases entry with ⟨identity, payload⟩
    simp only [extend_movement_bindings_loop.body,
      alma.minerva.metis.dot_fun.iter.DotFunIter.Insts.CoreIterTraitsIteratorIteratorPairDotSharedAV.next,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_tc_ok, HashInputs.document_exact]
    change (do
      let (old, next) ← alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        _root_.minerva.metis.dot.Dot.Insts.CoreCmpOrd held identity (movementBinding digest identity payload)
      if core.option.Option.is_some old then do
        let fault ← conflicting_document_binding identity
        ok (done (core.result.Result.Err fault, next))
      else ok (cont (next, (⟨⟨rest⟩⟩ : InputIter _root_.minerva.metis.metathesis.Metathesis)))) = _
    rw [EpochBasis.Refound.insert_exact]
    cases found : (seekDot identity held.entries).2.1 <;>
      simp [core.option.Option.is_some, step, found, conflicting_document_binding,
        alma.minerva.metis.dot.Dot.impl.station, alma.minerva.metis.dot.Dot.impl.counter,
        core.num.nonzero.NonZero.get, documentFault]
    rfl

private theorem cursor_body (digest : Digest) (station : Std.U32)
    (held : BindingMap (Array Std.U8 32#usize)) (iter : InputIter alma.collab.CursorAnchor) :
    extend_cursor_bindings_loop.body digest station held iter =
      ok (step (cursorBinding digest station) cursorFault (held, iter)) := by
  rcases iter with ⟨⟨remaining⟩⟩
  cases remaining with
  | nil => rfl
  | cons entry rest =>
    rcases entry with ⟨identity, payload⟩
    simp only [extend_cursor_bindings_loop.body,
      alma.minerva.metis.dot_fun.iter.DotFunIter.Insts.CoreIterTraitsIteratorIteratorPairDotSharedAV.next,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_tc_ok, HashInputs.cursor_exact]
    change (do
      let (old, next) ← alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        _root_.minerva.metis.dot.Dot.Insts.CoreCmpOrd held identity (cursorBinding digest station identity payload)
      if core.option.Option.is_some old then do
        let fault ← conflicting_cursor_binding identity
        ok (done (core.result.Result.Err fault, next))
      else ok (cont (next, (⟨⟨rest⟩⟩ : InputIter alma.collab.CursorAnchor)))) = _
    rw [EpochBasis.Refound.insert_exact]
    cases found : (seekDot identity held.entries).2.1 <;>
      simp [core.option.Option.is_some, step, found, conflicting_cursor_binding,
        alma.minerva.metis.dot.Dot.impl.station, alma.minerva.metis.dot.Dot.impl.counter,
        core.num.nonzero.NonZero.get, cursorFault]
    rfl

theorem movement_loop (digest : Digest) (held : BindingMap DocumentBinding)
    (iter : InputIter _root_.minerva.metis.metathesis.Metathesis) :
    extend_movement_bindings_loop digest held iter =
      ok (extend (movementBinding digest) documentFault held iter.inner.remaining) := by
  apply loop_exact
  rintro ⟨map, remaining⟩
  exact movement_body digest map remaining

theorem cursor_loop (digest : Digest) (station : Std.U32)
    (held : BindingMap (Array Std.U8 32#usize)) (iter : InputIter alma.collab.CursorAnchor) :
    extend_cursor_bindings_loop digest station held iter =
      ok (extend (cursorBinding digest station) cursorFault held iter.inner.remaining) := by
  apply loop_exact
  rintro ⟨map, remaining⟩
  exact cursor_body digest station map remaining

theorem movement_exact (digest : Digest)
    (moves : _root_.minerva.metis.metathesis.Metatheses) (held : BindingMap DocumentBinding) :
    extend_movement_bindings digest moves held =
      ok (extend (movementBinding digest) documentFault held moves.moves.entries.entries) := by
  change extend_movement_bindings_loop digest held ⟨⟨moves.moves.entries.entries⟩⟩ = _
  exact movement_loop digest held _

theorem cursor_exact (digest : Digest) (station : Std.U32)
    (register : _root_.minerva.metis.dot_fun.DotFun alma.collab.CursorAnchor)
    (held : BindingMap (Array Std.U8 32#usize)) :
    extend_cursor_bindings digest station register held =
      ok (extend (cursorBinding digest station) cursorFault held register.entries.entries) := by
  change extend_cursor_bindings_loop digest station held ⟨⟨register.entries.entries⟩⟩ = _
  exact cursor_loop digest station held _

abbrev CursorCommitment := Array Std.U8 32#usize
abbrev CursorMap := BindingMap CursorCommitment
abbrev Register := _root_.minerva.metis.dot_fun.DotFun alma.collab.CursorAnchor
abbrev RegisterIter := alma.minerva.metis.causal_store.dot_map.iter.DotMapIter Std.U32 Register

def collectRegisters (digest : Digest) (held : CursorMap) :
    List (Std.U32 × Register) → core.result.Result CursorMap CollabDeliveryError
  | [] => .Ok held
  | (station, register) :: rest =>
    match extend (cursorBinding digest station) cursorFault held register.entries.entries with
    | (.Err fault, _) => .Err fault
    | (.Ok (), next) => collectRegisters digest next rest

private def registerStep (digest : Digest) (state : CursorMap × RegisterIter) :
    ControlFlow (CursorMap × RegisterIter) (core.result.Result CursorMap CollabDeliveryError) :=
  match state.2.inner.remaining with
  | [] => .done (.Ok state.1)
  | (station, register) :: rest =>
    match extend (cursorBinding digest station) cursorFault state.1 register.entries.entries with
    | (.Err fault, _) => .done (.Err fault)
    | (.Ok (), next) => .cont (next, ⟨⟨rest⟩⟩)

private theorem register_body (digest : Digest) (held : CursorMap) (iter : RegisterIter) :
    cursor_binding_inventory_loop.body digest held iter = ok (registerStep digest (held, iter)) := by
  rcases iter with ⟨⟨remaining⟩⟩
  cases remaining with
  | nil => rfl
  | cons entry rest =>
    rcases entry with ⟨station, register⟩
    simp only [cursor_binding_inventory_loop.body,
      alma.minerva.metis.causal_store.dot_map.iter.DotMapIter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAS.next,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_tc_ok, cursor_exact]
    cases outcome : extend (cursorBinding digest station) cursorFault held register.entries.entries with
    | mk result next =>
      cases result <;> simp [registerStep, outcome,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem register_loop (digest : Digest) (held : CursorMap) (iter : RegisterIter) :
    cursor_binding_inventory_loop digest held iter =
      ok (collectRegisters digest held iter.inner.remaining) := by
  let target := collectRegisters digest held iter.inner.remaining
  have total : cursor_binding_inventory_loop digest held iter ⦃ result => result = target ⦄ := by
    apply loop.spec_decr_nat
      (measure := fun state : CursorMap × RegisterIter => state.2.inner.remaining.length)
      (inv := fun state => collectRegisters digest state.1 state.2.inner.remaining = target)
      (post := fun result => result = target)
    · rintro ⟨map, ⟨⟨remaining⟩⟩⟩ invariant
      dsimp only
      rw [register_body]
      cases remaining with
      | nil => simpa [registerStep, collectRegisters] using invariant
      | cons entry rest =>
        rcases entry with ⟨station, register⟩
        cases outcome : extend (cursorBinding digest station) cursorFault map register.entries.entries with
        | mk result next =>
          cases result with
          | Err fault => simpa [registerStep, collectRegisters, outcome] using invariant
          | Ok returned =>
            cases returned
            simp only [registerStep, outcome, spec_ok]
            exact ⟨by simpa [collectRegisters, outcome] using invariant, by simp⟩
    · rfl
  obtain ⟨result, execution, same⟩ := spec_imp_exists total
  exact execution.trans (congrArg ok same)

theorem registers_exact (digest : Digest)
    (registers : alma.minerva.metis.causal_store.dot_map.DotMap Std.U32 Register) :
    cursor_binding_inventory digest registers = ok (collectRegisters digest ⟨[]⟩ registers.entries.entries) := by
  change cursor_binding_inventory_loop digest ⟨[]⟩ ⟨⟨registers.entries.entries⟩⟩ = _
  exact register_loop digest _ _

/-- A repeated dot is refused across registers, regardless of commitment equality. -/
theorem registers_repeated_dot (digest : Digest) (identity : Dot)
    (leftStation rightStation : Std.U32) (leftAnchor rightAnchor : alma.collab.CursorAnchor) :
    cursor_binding_inventory digest
      ⟨⟨[(leftStation, ⟨⟨[(identity, leftAnchor)]⟩⟩),
          (rightStation, ⟨⟨[(identity, rightAnchor)]⟩⟩)]⟩⟩ = ok (.Err (cursorFault identity)) := by
  rw [registers_exact]
  simp [collectRegisters, extend, seekDot, insertDot, EpochBasis.Refound.compareDot]

abbrev TextStage := _root_.minerva.metis.rhapsody.Rhapsody →
  BindingMap DocumentBinding → Result (Extension DocumentBinding)

def specification (digest : Digest) (textStage : TextStage)
    (text : TextDelta) (cursors : CursorDelta) : Caller.Admission Minerva.Verification.Helly.Alma.Inventory := do
  let (result, documents) ← textStage text.pair.store ⟨[]⟩
  match result with
  | .Err fault => ok (.Err fault)
  | .Ok () =>
    let (result, documents) := extend (movementBinding digest) documentFault documents
      text.moves.store.moves.entries.entries
    match result with
    | .Err fault => ok (.Err fault)
    | .Ok () =>
      Caller.thenAdmission (ok (collectRegisters digest ⟨[]⟩ cursors.pair.store.entries.entries)) fun cursorValues =>
        ok (.Ok (documents, cursorValues))

theorem constructor_exact (digest : Digest) (textStage : TextStage)
    (text : TextDelta) (cursors : CursorDelta) :
    payload_binding_inventories digest textStage text cursors =
      specification digest textStage text cursors := by
  cases textResult : textStage text.pair.store ⟨[]⟩ with
  | fail fault =>
    simp [payload_binding_inventories, specification,
      alloc.collections.btree.map.BTreeMapKVGlobal.new,
      alma.minerva.metis.causal_store.pair.Dotted.impl.store, textResult]
  | div =>
    simp [payload_binding_inventories, specification,
      alloc.collections.btree.map.BTreeMapKVGlobal.new,
      alma.minerva.metis.causal_store.pair.Dotted.impl.store, textResult]
  | ok result =>
    rcases result with ⟨outcome, documents⟩
    cases outcome with
    | Err fault =>
      simp [payload_binding_inventories, specification,
        alloc.collections.btree.map.BTreeMapKVGlobal.new,
        alma.minerva.metis.causal_store.pair.Dotted.impl.store, textResult,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok value =>
      cases value
      rcases movementResult : extend (movementBinding digest) documentFault documents
        text.moves.store.moves.entries.entries with ⟨outcome, finalDocuments⟩
      cases outcome <;>
        simp [payload_binding_inventories, specification,
          alloc.collections.btree.map.BTreeMapKVGlobal.new,
          alma.minerva.metis.causal_store.pair.Dotted.impl.store, textResult,
          movement_exact, movementResult, registers_exact, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          Caller.thenAdmission]
      cases collectRegisters digest ⟨[]⟩ cursors.pair.store.entries.entries <;> rfl

/-- The concrete constructor replaces the caller parameter; only text formation remains an explicit stage. -/
theorem caller_exact (digest : Digest) (textStage : TextStage)
    (self other : CollabDelta) :
    CollabDelta.validate_compatible_with
      (payload_binding_inventories digest textStage) self other =
      Caller.specification (specification digest textStage) self other := by
  rw [Caller.correspondence]
  have same : payload_binding_inventories digest textStage =
      specification digest textStage := by
    funext text cursors
    exact constructor_exact digest textStage text cursors
  rw [same]

theorem extend_ordered (binding : Dot → V → W) (fault : Dot → CollabDeliveryError)
    (held : BindingMap W) (incoming : List (Dot × V)) (ordered : Ordered held.entries) :
    Ordered (extend binding fault held incoming).2.entries := by
  induction incoming generalizing held with
  | nil => exact ordered
  | cons entry rest ih =>
    rcases entry with ⟨identity, payload⟩
    simp only [extend]
    cases (seekDot identity held.entries).2.1 with
    | some old => exact ordered.insert identity (binding identity payload)
    | none => exact ih _ (ordered.insert identity (binding identity payload))

/-- Refusal exposes the replacement locally, even when it equals the old binding. -/
theorem duplicate_refusal (binding : Dot → V → W) (fault : Dot → CollabDeliveryError)
    (held : BindingMap W) (identity : Dot) (payload : V) (rest : List (Dot × V))
    (old : W) (duplicate : (seekDot identity held.entries).2.1 = some old) :
    extend binding fault held ((identity, payload) :: rest) =
      (.Err (fault identity), ⟨insertDot identity (binding identity payload) held.entries⟩) := by
  simp [extend, duplicate]

/-- Successful construction retains exactly the old and supplied bindings. -/
theorem success_support (binding : Dot → V → W) (fault : Dot → CollabDeliveryError)
    (held : BindingMap W) (incoming : List (Dot × V))
    (success : (extend binding fault held incoming).1 = .Ok ()) (pair : Dot × W) :
    pair ∈ (extend binding fault held incoming).2.entries ↔
      pair ∈ held.entries ∨ ∃ identity payload,
        (identity, payload) ∈ incoming ∧ pair = (identity, binding identity payload) := by
  induction incoming generalizing held with
  | nil => simp [extend]
  | cons entry rest ih =>
    rcases entry with ⟨identity, payload⟩
    cases found : (seekDot identity held.entries).2.1 with
    | some old => simp [extend, found] at success
    | none =>
      simp only [extend, found] at success ⊢
      rw [ih _ success, EpochBasis.Refound.insertDot_fresh_mem found]
      constructor
      · rintro ((same | prior) | ⟨key, value, member, same⟩)
        · exact Or.inr ⟨identity, payload, by simp, same⟩
        · exact Or.inl prior
        · exact Or.inr ⟨key, value, List.mem_cons_of_mem _ member, same⟩
      · rintro (prior | ⟨key, value, member, same⟩)
        · exact Or.inl (Or.inr prior)
        · rcases List.mem_cons.mp member with equal | member
          · cases equal
            exact Or.inl (Or.inl same)
          · exact Or.inr ⟨key, value, member, same⟩

theorem registers_ordered (digest : Digest) (held : CursorMap)
    (incoming : List (Std.U32 × Register)) (result : CursorMap)
    (success : collectRegisters digest held incoming = .Ok result)
    (ordered : Ordered held.entries) : Ordered result.entries := by
  induction incoming generalizing held with
  | nil =>
    cases success
    exact ordered
  | cons entry rest ih =>
    rcases entry with ⟨station, register⟩
    cases outcome : extend (cursorBinding digest station) cursorFault held register.entries.entries with
    | mk verdict next =>
      cases verdict with
      | Err fault => simp [collectRegisters, outcome] at success
      | Ok returned =>
        cases returned
        apply ih next (by simpa [collectRegisters, outcome] using success)
        simpa [outcome] using extend_ordered (cursorBinding digest station) cursorFault
          held register.entries.entries ordered

/-- Register provenance determines each entry's commitment, even across equal dots. -/
def registerBindings (digest : Digest) (registers : List (Std.U32 × Register)) :
    List (Dot × CursorCommitment) :=
  registers.flatMap fun (station, register) =>
    register.entries.entries.map fun (identity, anchor) =>
      (identity, cursorBinding digest station identity anchor)

theorem registers_support (digest : Digest) (held : CursorMap)
    (incoming : List (Std.U32 × Register)) (result : CursorMap)
    (success : collectRegisters digest held incoming = .Ok result)
    (pair : Dot × CursorCommitment) :
    pair ∈ result.entries ↔ pair ∈ held.entries ∨ pair ∈ registerBindings digest incoming := by
  induction incoming generalizing held with
  | nil =>
    cases success
    simp [registerBindings]
  | cons entry rest ih =>
    rcases entry with ⟨station, register⟩
    cases outcome : extend (cursorBinding digest station) cursorFault held register.entries.entries with
    | mk verdict next =>
      cases verdict with
      | Err fault => simp [collectRegisters, outcome] at success
      | Ok returned =>
        cases returned
        have entries := success_support (cursorBinding digest station) cursorFault held
          register.entries.entries (by simp [outcome]) pair
        simp only [outcome] at entries
        rw [ih next (by simpa [collectRegisters, outcome] using success), entries]
        simp only [registerBindings, List.flatMap_cons, List.mem_append, List.mem_map]
        constructor
        · rintro ((prior | ⟨identity, anchor, member, same⟩) | later)
          · exact Or.inl prior
          · exact Or.inr (Or.inl ⟨(identity, anchor), member, same.symm⟩)
          · exact Or.inr (Or.inr later)
        · rintro (prior | (⟨⟨identity, anchor⟩, member, same⟩ | later))
          · exact Or.inl (Or.inl prior)
          · exact Or.inl (Or.inr ⟨identity, anchor, member, same.symm⟩)
          · exact Or.inr later

/-- Successful generated construction supplies its own ordering and support evidence. -/
theorem registers_formed (digest : Digest)
    (registers : alma.minerva.metis.causal_store.dot_map.DotMap Std.U32 Register)
    (result : CursorMap)
    (execution : cursor_binding_inventory digest registers = ok (.Ok result)) :
    Ordered result.entries ∧
      ∀ pair, pair ∈ result.entries ↔ pair ∈ registerBindings digest registers.entries.entries := by
  have success : collectRegisters digest ⟨[]⟩ registers.entries.entries = .Ok result := by
    exact Result.ok.inj ((registers_exact digest registers).symm.trans execution)
  constructor
  · exact registers_ordered digest ⟨[]⟩ _ result success (by simp [Ordered])
  · intro pair
    simpa using registers_support digest ⟨[]⟩ _ result success pair

/-- A returned whole inventory contains the actual successful cursor subcall. -/
theorem constructor_cursor_return (digest : Digest) (textStage : TextStage)
    (text : TextDelta) (cursors : CursorDelta) (result : Minerva.Verification.Helly.Alma.Inventory)
    (execution : payload_binding_inventories digest textStage text cursors = ok (.Ok result)) :
    cursor_binding_inventory digest cursors.pair.store = ok (.Ok result.2) := by
  rw [constructor_exact] at execution
  cases textResult : textStage text.pair.store ⟨[]⟩ with
  | fail fault => simp [specification, textResult] at execution
  | div => simp [specification, textResult] at execution
  | ok value =>
    rcases value with ⟨verdict, documents⟩
    cases verdict with
    | Err fault => simp [specification, textResult] at execution
    | Ok returned =>
      cases returned
      rcases movementResult : extend (movementBinding digest) documentFault documents
        text.moves.store.moves.entries.entries with ⟨verdict, finalDocuments⟩
      cases verdict with
      | Err fault => simp [specification, textResult, movementResult] at execution
      | Ok returned =>
        cases returned
        cases cursorResult : collectRegisters digest ⟨[]⟩ cursors.pair.store.entries.entries with
        | Err fault =>
          simp [specification, textResult, movementResult, Caller.thenAdmission, cursorResult] at execution
        | Ok cursorValues =>
          simp [specification, textResult, movementResult, Caller.thenAdmission, cursorResult] at execution
          cases execution
          exact (registers_exact digest cursors.pair.store).trans (by rw [cursorResult])

/-- Cursor ordering follows from construction; glyph and document formation remain explicit. -/
theorem successful_inventories_joint_iff (digest : Digest) (textStage : TextStage)
    (self other : CollabDelta)
    (generation : self.generation = other.generation)
    (basis : self.basis = other.basis)
    (lineage : self.lineage = other.lineage)
    (known incoming : Minerva.Verification.Helly.Alma.Inventory)
    (knownReturn : payload_binding_inventories digest textStage self.text self.cursors = ok (.Ok known))
    (incomingReturn : payload_binding_inventories digest textStage other.text other.cursors = ok (.Ok incoming))
    (glyphOrder : Ordered other.text.glyphs.entries)
    (documentOrder : Ordered incoming.1.entries) :
    CollabDelta.validate_compatible_with
      (payload_binding_inventories digest textStage) self other = ok (.Ok ()) ↔
      (∃ joint, Minerva.Order.PartialAssignment.ExactJoint
        (Minerva.Verification.Helly.Alma.bindingFamily id self.text.glyphs.entries other.text.glyphs.entries) joint) ∧
      (∃ joint, Minerva.Order.PartialAssignment.ExactJoint
        (Minerva.Verification.Helly.Alma.bindingFamily Minerva.Verification.Helly.Alma.documentValue known.1.entries incoming.1.entries) joint) ∧
      (∃ joint, Minerva.Order.PartialAssignment.ExactJoint
        (Minerva.Verification.Helly.Alma.bindingFamily id known.2.entries incoming.2.entries) joint) := by
  have cursorReturn := constructor_cursor_return digest textStage other.text other.cursors incoming incomingReturn
  have cursorOrder := (registers_formed digest other.cursors.pair.store incoming.2 cursorReturn).1
  exact Caller.successful_inventories_joint_iff _ self other generation basis lineage
    known incoming knownReturn incomingReturn glyphOrder documentOrder cursorOrder

end Minerva.Verification.Helly.Alma.Inventory

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.movement_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.movement_loop

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.cursor_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.cursor_loop

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.movement_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.movement_exact

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.cursor_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.cursor_exact

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.constructor_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.constructor_exact

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.caller_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.caller_exact

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.extend_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.extend_ordered

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.duplicate_refusal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.duplicate_refusal

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.success_support' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.success_support

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.register_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.register_loop

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.registers_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.registers_exact

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.registers_repeated_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.registers_repeated_dot

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.registers_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.registers_ordered

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.registers_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.registers_support

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.registers_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.registers_formed

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.constructor_cursor_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.constructor_cursor_return

/-- info: 'Minerva.Verification.Helly.Alma.Inventory.successful_inventories_joint_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Inventory.successful_inventories_joint_iff
